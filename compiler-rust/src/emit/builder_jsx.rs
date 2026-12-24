//! The JSX elements of the builder (THREE_TREES 11.4, "T6d: statements,
//! functions, JSX and the program"): each is built as the call it is in
//! JavaScript, and the seal has it written as JSX where the unit keeps it.
//!
//! A `Jsx` has none of `PURE`, `STRICT`, `DELAY_SAFE`, `SUBEXPR` and
//! `DUPLICABLE` (`bir/j/facts.rs`). `flag::JSX` starts at an element whose
//! header lets it print as JSX in a unit that preserves JSX, and is inherited.
//!
//! The props object and the array of children have no row. They hold operands,
//! and [`each_part`] looks through them.
use super::Unsupported;
use super::builder::{Builder, INHERITED, J, Kind, Mark, Row, flag};
use super::builder_shape::{self as shape, Key, argument_value, element_value, is_row, property_key, property_value, symbol_key};
use crate::js_ir::printer;
use oxc_allocator::{Box as ArenaBox, GetAllocator, Vec as ArenaVec};
use oxc_ast::ast::*;
use oxc_span::SPAN;
use oxc_syntax::node::NodeId;

/// [`Row::aux`] of a [`Kind::Jsx`] on the builder.
pub(crate) mod jsx {
    /// The element has a list of children.
    pub const CHILDREN: u8 = 1 << 0;
    /// The header lets the element print as JSX.
    pub const PRESERVE: u8 = 1 << 1;
    /// The element is `<>...</>`.
    pub const FRAGMENT: u8 = 1 << 2;
}

/// The operands of an element since the mark, after its tag: a spread, one
/// value per key, the children, the key. 12 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Element {
    /// Their number, `None` for an element without a children list.
    pub children: Option<u32>,
    pub spread: bool,
    pub key: bool,
    /// The children are printed as an array.
    pub multi: bool,
    pub fragment: bool,
}

/// The operands an argument holds: of the props object of an element each
/// value and each child, else the argument. O(their number).
pub(super) fn each_part<'s, 'a>(value: &'s Expression<'a>, each: &mut impl FnMut(&'s Expression<'a>)) {
    match value {
        Expression::ObjectExpression(props) if !is_row(value) => {
            for value in props.properties.iter().map(property_value) {
                match value {
                    Expression::ArrayExpression(children) if !is_row(value) => {
                        children.elements.iter().map(element_value).for_each(&mut *each)
                    }
                    value => each(value),
                }
            }
        }
        value => each(value),
    }
}

/// [`each_part`], to be changed.
pub(super) fn each_part_mut<'s, 'a>(value: &'s mut Expression<'a>, each: &mut impl FnMut(&'s mut Expression<'a>)) {
    if is_row(value) || !matches!(value, Expression::ObjectExpression(_)) {
        return each(value);
    }
    let Expression::ObjectExpression(props) = value else { unreachable!("just matched") };
    for value in props.properties.iter_mut().map(shape::property_value_mut) {
        if is_row(value) || !matches!(value, Expression::ArrayExpression(_)) {
            each(value);
        } else if let Expression::ArrayExpression(children) = value {
            children.elements.iter_mut().map(shape::element_value_mut).for_each(&mut *each);
        }
    }
}

/// The value inside `Some`s that print as their value. O(their number).
fn through_some<'s, 'a>(b: &Builder<'a>, mut value: &'s Expression<'a>) -> &'s Expression<'a> {
    while let Expression::ParenthesizedExpression(node) = value
        && b.row(value).kind == Kind::Optional
    {
        value = &node.expression;
    }
    value
}

impl<'a> Builder<'a> {
    /// A JSX element as the call it is in JavaScript, `callee(tag, {...spread,
    /// name: value, children}, key)` (OCaml `js_dump.ml:1107`), from the
    /// operands since `mark`: the tag and what `element` says. `keys` and
    /// `text` are as [`Builder::object`] takes them, `info` is the lowering's
    /// id of the header. A spread without anything beside it is the argument
    /// itself; one child is written without an array unless `multi`. With
    /// [`Builder::preserve`] the row says whether the header lets the element
    /// print as JSX, for [`Builder::write_element`].
    ///
    /// `Err` for a spread child and for a spread among the keys. One step, one
    /// per operand, and the bytes of the names. Panics when the operands are
    /// not those `element` and `keys` say.
    pub fn jsx<'s>(
        &mut self,
        callee: J<'a>,
        mark: Mark,
        element: Element,
        keys: impl ExactSizeIterator<Item = Key>,
        text: impl Fn(u32) -> &'s str,
        info: u32,
    ) -> Result<J<'a>, Unsupported> {
        let start = mark.0 as usize;
        let count = self.operands.len() - start;
        let children = element.children.unwrap_or(0) as usize;
        let said = 1 + usize::from(element.spread) + keys.len() + children + usize::from(element.key);
        assert_eq!(count, said, "the operands of an element");
        if self.operands[start..].iter().any(|operand| operand.row.kind == Kind::Spread) {
            return Err(Unsupported("standalone spread"));
        }
        let mut flags = callee.row.flags;
        let Self { ast, operands, .. } = self;
        let mut operands = operands.drain(start..).map(|operand| {
            flags |= operand.row.flags;
            operand.expr
        });
        let mut next = || operands.next().expect("an operand of the element");
        let mut printable = element.children.is_none_or(|count| (count >= 2) == element.multi);
        let fragment = element.fragment && !element.spread && !element.key && keys.len() == 0;
        let mut arguments = ArenaVec::with_capacity_in(2 + usize::from(element.key), ast);
        arguments.push(Argument::from(next()));
        let spread = element.spread.then(&mut next);
        let props = match spread {
            Some(spread) if keys.len() == 0 && element.children.is_none() => spread,
            spread => {
                let room = usize::from(spread.is_some()) + keys.len() + usize::from(element.children.is_some());
                let mut properties = ArenaVec::with_capacity_in(room, ast);
                properties.extend(spread.map(|value| ObjectPropertyKind::SpreadProperty(shape::spread(value, ast))));
                for key in keys {
                    let key = match key {
                        Key::Name(name) => {
                            let name = text(name);
                            printable &= printer::is_jsx_attribute_name(printer::unwrap_uppercase_exotic(name));
                            property_key(name, ast)
                        }
                        Key::Symbol => {
                            printable = false;
                            symbol_key(ast)
                        }
                        Key::Spread | Key::RecordSpread => return Err(Unsupported("standalone spread")),
                    };
                    properties.push(shape::property(key, next(), ast));
                }
                if element.children.is_some() {
                    let value = if children == 1 && !element.multi {
                        next()
                    } else {
                        let mut list = ArenaVec::with_capacity_in(children, ast);
                        list.extend((0..children).map(|_| ArrayExpressionElement::from(next())));
                        Expression::new_array_expression(SPAN, list, ast)
                    };
                    properties.push(shape::property(property_key("children", ast), value, ast));
                }
                Expression::new_object_expression(SPAN, properties, ast)
            }
        };
        arguments.push(Argument::from(props));
        if element.key {
            arguments.push(Argument::from(next()));
        }
        drop(operands);
        self.steps += count as u64;
        flags &= INHERITED;
        let mut aux = if element.children.is_some() { jsx::CHILDREN } else { 0 };
        if self.preserve && printable {
            flags |= flag::JSX;
            aux |= jsx::PRESERVE | if fragment { jsx::FRAGMENT } else { 0 };
        }
        let expr = Expression::new_call_expression(SPAN, callee.expr, None, arguments, false, &self.ast);
        Ok(self.attach(expr, Row { flags, kind: Kind::Jsx, aux, payload: info }))
    }

    /// Whether JSX can name `tag` (`printer::is_jsx_tag`): an intrinsic
    /// element, a variable or module `named` says is spelled as a component
    /// is, or dotted members of one. `Err` for members of a value that itself
    /// is read by a string. One step per member, and the bytes of a string.
    fn is_tag(&mut self, tag: &Expression<'a>, named: impl Fn(u32) -> bool) -> Result<bool, Unsupported> {
        let row = self.row(tag);
        let variable = |name: &IdentifierReference<'a>| match name.reference_id.get() {
            Some(id) => named(id.index() as u32),
            None => printer::is_jsx_value_name(&name.name),
        };
        Ok(match (row.kind, tag) {
            (Kind::Str, Expression::StringLiteral(name)) => match name.value.as_bytes() {
                [first, rest @ ..] => first.is_ascii_lowercase() && rest.iter().all(|c| printer::is_jsx_name_char(*c, true)),
                [] => false,
            },
            (Kind::Var | Kind::Named | Kind::Qualified, Expression::Identifier(name)) => variable(name),
            (Kind::Qualified, tag) => matches!(tag, Expression::StaticMemberExpression(_)),
            (Kind::Dot, mut tag) => loop {
                match (self.row(tag), tag) {
                    (Row { kind: Kind::Dot, aux: 0, .. }, Expression::StaticMemberExpression(node)) => {
                        self.steps += 1;
                        tag = &node.object;
                    }
                    (Row { kind: Kind::Qualified, .. }, Expression::ComputedMemberExpression(_)) => {
                        return Err(Unsupported("JSX computed tag"));
                    }
                    (row, _) => break matches!(row.kind, Kind::Var | Kind::Named | Kind::Qualified),
                }
            },
            _ => false,
        })
    }

    /// A tag [`Builder::is_tag`] accepts, as the name of an element, and once
    /// more when `closed`. One step per member of each.
    fn tag_name(&mut self, tag: Expression<'a>, closed: bool) -> (JSXElementName<'a>, Option<JSXElementName<'a>>) {
        let mut members = ArenaVec::new_in(&self.ast);
        let mut tag = tag;
        while let Expression::StaticMemberExpression(node) = tag {
            let node = node.unbox();
            members.push(node.property.name);
            tag = node.object;
        }
        self.steps += members.len() as u64 * (1 + u64::from(closed));
        match tag {
            Expression::StringLiteral(name) => {
                let name = name.value.as_str().expect("an ASCII name");
                let identifier = || JSXElementName::Identifier(ArenaBox::new_in(JSXIdentifier::new(SPAN, name, &self.ast), &self.ast));
                (identifier(), closed.then(identifier))
            }
            Expression::Identifier(name) => {
                let second = closed.then(|| self.member_name(ArenaBox::new_in(self.again(&name), &self.ast), &members));
                (self.member_name(name, &members), second)
            }
            _ => unreachable!("a tag JSX cannot name"),
        }
    }

    /// `name` and its `members`, the last first. O(members).
    fn member_name(&self, name: ArenaBox<'a, IdentifierReference<'a>>, members: &[Ident<'a>]) -> JSXElementName<'a> {
        let ast = &self.ast;
        let Some((first, rest)) = members.split_last() else { return JSXElementName::IdentifierReference(name) };
        let member = |object, name: &Ident<'a>| {
            ArenaBox::new_in(JSXMemberExpression::new(SPAN, object, JSXIdentifier::new(SPAN, *name, ast), ast), ast)
        };
        let first = member(JSXMemberExpressionObject::IdentifierReference(name), first);
        let named = rest.iter().rev().fold(first, |object, name| member(JSXMemberExpressionObject::MemberExpression(object), name));
        JSXElementName::MemberExpression(named)
    }

    /// The print form of `element` as JSX (OCaml `js_dump.ml:1173`,
    /// `print_jsx`), its children on lines of their own under `indent` levels,
    /// when its header and its tag let it: `named` says whether a variable or
    /// module is spelled as a component is. Returns whether it is written;
    /// else it stays the call it is, as does an expression that is no
    /// element. The elements among its operands are written before it. The
    /// callee, and the tag of `<>`, are dropped: JSX has no place for them.
    ///
    /// `Err` for a sequence as an attribute or a child, whose parentheses
    /// `oxc_codegen` drops. One step per attribute and child, two or
    /// three per member of the tag, and the bytes of its name; one string of the indentation for all children.
    pub fn write_element(&mut self, element: &mut Expression<'a>, indent: usize, named: impl Fn(u32) -> bool) -> Result<bool, Unsupported> {
        let row = self.row(element);
        if row.kind != Kind::Jsx || row.aux & jsx::PRESERVE == 0 {
            return Ok(false);
        }
        let Expression::CallExpression(call) = &*element else { panic!("an element written twice") };
        let fragment = row.aux & jsx::FRAGMENT != 0;
        if !fragment && !self.is_tag(argument_value(&call.arguments[0]), named)? {
            return Ok(false);
        }
        let mut sequence = false;
        let mut check = |value: &Expression<'a>| sequence |= self.row(through_some(self, value)).kind == Kind::Seq;
        for argument in &call.arguments[1..] {
            let value = argument_value(argument);
            match value {
                // The one operand JSX has parentheses for.
                Expression::ObjectExpression(props) if !is_row(value) => {
                    let spread = props.properties.first().is_some_and(ObjectPropertyKind::is_spread);
                    let mut skip = spread;
                    each_part(value, &mut |value| {
                        if !std::mem::take(&mut skip) {
                            check(value);
                        }
                    });
                }
                _ if std::ptr::eq(argument, &call.arguments[1]) => {}
                key => check(key),
            }
        }
        if sequence {
            return Err(Unsupported("JSX sequence container"));
        }
        let id = element.node_id();
        let taken = std::mem::replace(element, Expression::new_null_literal(SPAN, &self.ast));
        let Expression::CallExpression(call) = taken else { unreachable!("checked above") };
        let mut arguments = call.unbox().arguments;
        let key = (arguments.len() == 3).then(|| arguments.pop().expect("the key").into_expression());
        let props = arguments.pop().expect("the props").into_expression();
        let tag = arguments.pop().expect("the tag").into_expression();
        let mut attributes = ArenaVec::new_in(&self.ast);
        attributes.extend(key.map(|key| self.attribute("key".into(), key)));
        let mut children = None;
        if is_row(&props) {
            attributes.push(self.spread_attribute(props));
        } else {
            let Expression::ObjectExpression(props) = props else { unreachable!("the props of an element") };
            let mut properties = props.unbox().properties;
            if row.aux & jsx::CHILDREN != 0 {
                children = properties.pop().map(property_into);
            }
            attributes.reserve(properties.len());
            for entry in properties {
                attributes.push(match entry {
                    ObjectPropertyKind::SpreadProperty(node) => self.spread_attribute(node.unbox().argument),
                    ObjectPropertyKind::ObjectProperty(node) => {
                        let node = node.unbox();
                        let name = match node.key {
                            PropertyKey::StaticIdentifier(name) => name.name,
                            PropertyKey::StringLiteral(name) => name.value.as_str().expect("an ASCII name").into(),
                            _ => unreachable!("a key JSX cannot name"),
                        };
                        self.attribute(name, node.value)
                    }
                });
            }
        }
        self.steps += attributes.len() as u64;
        let children = match children {
            Some(value) => {
                let has_attributes = !attributes.is_empty();
                Some(self.jsx_children(value, indent, has_attributes))
            }
            None => None,
        };
        let has_children = children.is_some();
        let children = children.unwrap_or_else(|| ArenaVec::new_in(&self.ast));
        *element = if fragment {
            let (opening, closing) = (JSXOpeningFragment::new(SPAN, &self.ast), JSXClosingFragment::new(SPAN, &self.ast));
            Expression::new_jsx_fragment(SPAN, opening, children, closing, &self.ast)
        } else {
            let (name, second) = self.tag_name(tag, has_children);
            let closing = second.map(|name| ArenaBox::new_in(JSXClosingElement::new(SPAN, name, &self.ast), &self.ast));
            let opening = JSXOpeningElement::new(SPAN, name, None, attributes, &self.ast);
            Expression::new_jsx_element(SPAN, ArenaBox::new_in(opening, &self.ast), children, closing, &self.ast)
        };
        element.set_node_id(id);
        Ok(true)
    }

    /// `{value}` in JSX. O(1).
    fn container(&self, value: Expression<'a>) -> ArenaBox<'a, JSXExpressionContainer<'a>> {
        ArenaBox::new_in(JSXExpressionContainer::new(SPAN, JSXExpression::from(value), &self.ast), &self.ast)
    }

    /// `name={value}`, also for a string. O(1).
    fn attribute(&self, name: Ident<'a>, value: Expression<'a>) -> JSXAttributeItem<'a> {
        let name = JSXAttributeName::Identifier(ArenaBox::new_in(JSXIdentifier::new(SPAN, name, &self.ast), &self.ast));
        let value = JSXAttributeValue::ExpressionContainer(self.container(value));
        JSXAttributeItem::Attribute(ArenaBox::new_in(JSXAttribute::new(SPAN, name, Some(value), &self.ast), &self.ast))
    }

    /// `{...value}` among attributes. O(1).
    fn spread_attribute(&self, value: Expression<'a>) -> JSXAttributeItem<'a> {
        JSXAttributeItem::SpreadAttribute(ArenaBox::new_in(JSXSpreadAttribute::new(SPAN, value, &self.ast), &self.ast))
    }

    /// The children `value` holds, one or an array of them, each on a line of
    /// its own. An element is a child itself, also under `Some`s that print as
    /// their value; anything else stands in braces. One step per child.
    fn jsx_children(&mut self, value: Expression<'a>, indent: usize, attributes: bool) -> ArenaVec<'a, JSXChild<'a>> {
        self.text.clear();
        self.text.push('\n');
        self.text.extend(std::iter::repeat_n("  ", indent + 1));
        let line = self.ast.allocator().alloc_str(&self.text);
        let text = |line: &'a str| JSXChild::Text(ArenaBox::new_in(JSXText::new(SPAN, line, Some(line.into()), &self.ast), &self.ast));
        let child = |mut value: Expression<'a>| {
            let mut inner = &value;
            while let Expression::ParenthesizedExpression(node) = inner {
                inner = &node.expression;
            }
            if matches!(inner, Expression::JSXElement(_) | Expression::JSXFragment(_)) {
                while let Expression::ParenthesizedExpression(node) = value {
                    value = node.unbox().expression;
                }
            }
            match value {
                Expression::JSXElement(node) => JSXChild::Element(node),
                Expression::JSXFragment(node) => JSXChild::Fragment(node),
                value => JSXChild::ExpressionContainer(self.container(value)),
            }
        };
        let mut children;
        match value {
            Expression::ArrayExpression(node) if node.node_id.get() == NodeId::DUMMY => {
                let elements = node.unbox().elements;
                children = ArenaVec::with_capacity_in(2 * elements.len() + 1, &self.ast);
                for element in elements {
                    children.push(text(line));
                    children.push(child(element.into_expression()));
                }
            }
            value => {
                children = ArenaVec::with_capacity_in(3, &self.ast);
                children.push(text(line));
                children.push(child(value));
            }
        }
        let count = children.len() / 2;
        if attributes || count > 0 {
            children.push(text(&line[..line.len() - 2]));
        }
        self.steps += count as u64;
        children
    }
}

/// The value of a property that is no spread. O(1).
fn property_into<'a>(entry: ObjectPropertyKind<'a>) -> Expression<'a> {
    match entry {
        ObjectPropertyKind::ObjectProperty(node) => node.unbox().value,
        ObjectPropertyKind::SpreadProperty(_) => unreachable!("the children of an element"),
    }
}
