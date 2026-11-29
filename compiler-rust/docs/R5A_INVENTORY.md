# R5a source inventory

Read commit `2f33ac3d199d50abc21f40eb0404068ba6c15b5e`. After `git fetch origin`, `git rev-parse HEAD origin/ocaml-to-rust-rewrite` returned the same commit for both. No branch switch. The target rows and scope are specified in compiler-rust/docs/CHECKER_REWRITE.md:727–754,1693–1720. This is a partial inventory: verification stops short of transitive form/error reachability, equivalent kernel operations, Rust port body differences, semantic downstream reader counts and exact declaration-only unit membership. Search rows are not parity findings.

## 1. compiler/ml/typedecl.ml

**61 source bindings / 61 rows** — `git grep -cE '^(let |and )' HEAD -- compiler/ml/typedecl.ml`. Includes shadowing wrappers, value bindings and printer registration. Lines below refer to this file. Forms are given at the operation, not a transitive call graph. Module references include passed functions and constants. Diagnostics are local sites, including warnings registered by callbacks; transitive diagnostics and exhaustive form reachability not checked.

| Lines · binding | Operation / forms | Module references · line | Error or warning · line |
|---|---|---|---|
| 61–63 `get_representation_from_attributes` | Reads @unboxed to select boxed/unboxed. | Builtin_attributes.has_unboxed 62 | — |
| 67–103 `enter_type` | Enters an abstract stub with fresh parameters and optional manifest variable for recursive groups or row names; rejects nonrec GADT. | Btype.is_row_name 78; Btype.newgenvar 85; Ctype.newvar 92; Env.add_type 103 | Nonrec_gadt 75 |
| 105–119 `update_type` | Unifies a temporary manifest with the newly entered recursive constructor applied to fresh parameters. | Env.find_type 107; Ctype.newvar 111; Ctype.unify 118; Ctype.newconstr 118 | Type_clash 119 |
| 122–136 `is_fixed_type` | Detects private abstract manifests ending, through aliases, in an open object or non-static variant syntax. | — | — |
| 139–156 `set_fixed_row` | Replaces the fixed object's or variant's row tail with the synthetic row constructor. | Ctype.expand_head 143; Btype.row_repr 148; Btype.static_row 150; Btype.newgenty 150; Ctype.flatten_fields 151; Btype.is_Tvar 154 | Bad_fixed_type 152,155 |
| 165–170 `make_params` | Translates variance-bearing parameters and converts Already_bound to a declaration error. | Typetexp.transl_type_param 167 | Repeated_parameter 168 |
| 172–231 `transl_labels` | Checks record and inline-record label uniqueness and duplicate @as; produces typed and Types labels with runtime names, optionality and mutability. | Builtin_attributes.warning_scope 193; Typetexp.transl_simple_type 195 | Duplicate_label 176 |
| 233–237 `first_non_spread_field` | Finds the first record field not named ellipsis. | — | — |
| 239–287 `transl_constructor_arguments` | Translates constructor tuple arguments or inline labels; expands record spreads, reinterpreting unresolved spread-only arguments as objects. | Typetexp.transl_simple_type 241,260,286 | Object_spread_with_record_field 269 |
| 289–305 `rewrite_optional_inline_record_fields` | Wraps optional inline-record field types in option before translation. | — | — |
| 307–331 `make_constructor` | Translates ordinary arguments closed; for GADTs narrows variable context and checks the result constructor path before widening. | Typetexp.narrow 315; Typetexp.reset_type_variables 316; Typetexp.transl_simple_type 318; Ctype.repr 321; Path.same 322; Ctype.newconstr 328; Typetexp.widen 330 | Constraint_failed 327 |
| 347–412 `check_manifest_annotation` | Checks abbreviation runtime claims against manifest payload kind, abstractness, undefinedness and privacy (errors belong to Ast_untagged_variants). | — | — |
| 414–790 `transl_declaration` | Translates parameters, constraints, abstract/open/record/variant kinds and manifest; selects unboxing, expands spreads, copies @tag, checks constraints, fixed rows and cyclic abbreviations. | Typetexp.reset_type_variables 420; Ctype.begin_def 421; Typetexp.transl_simple_type 427,428,735; Ctype.extract_concrete_typedecl 537; Builtin_attributes.warning_scope 638; Ctype.unify 761; Ctype.end_def 765; Env.lookup_type 769; Ctype.cyclic_abbrev 777 | Bad_unboxed_attribute 439,443,447,452; Constraint_on_gadt 476; Duplicate_constructor 488; Duplicate_label 683; Object_spread_with_record_field 709; Inconsistent_constraint 763; Recursive_abbrev 778 |
| 794–799 `generalize_decl` | Generalizes parameters, member types and manifest. | Ctype.generalize 795,796,799; Btype.iter_type_expr_kind 796 | — |
| 806–824 `check_constraints_rec` | Traverses each distinct type, enforces fresh constructor constraints and checks matching, instantiating poly bodies. | Ctype.repr 807; Ctype.newvar 813; Ctype.newconstr 814; Ctype.enforce_constraints 815; Ctype.matches 818; Ctype.instance_poly 822; Btype.iter_type_expr 824 | Unavailable_type_constructor 817; Constraint_failed 819 |
| 828–837 `check_constraints_labels` | Checks typed label constraints at the matching source field location. | — | — |
| 839–894 `check_constraints` | Checks constructor args/results, record fields and manifests; suppresses manifest walk when group record-as-object flag is set. | — | — |
| 901–926 `check_coherence` | Compares a re-exported record/variant/open declaration with the equation target after substituting its path. | Ctype.repr 907; Env.find_type 910; Ctype.equal 914; Path.last 918; Subst.type_declaration 919; Subst.add_type 920; Subst.identity 920 | Definition_mismatch 923,925; Unavailable_type_constructor 924 |
| 928–929 `check_abbrev` | Checks coherence at the source declaration location. | — | — |
| 933–986 `check_well_founded` | Walks child and expansion paths tracking parents; resets ancestry at objects/variants and backtracks on unification failure. | Btype.repr 936; Path.same 940; Path.name 942,943; Btype.iter_type_expr 965,974; Ctype.try_expand_once_opt 976; Btype.snapshot 982; Ctype.wrap_trace_gadt_instances 983; Btype.backtrack 986 | Recursive_abbrev 942; Cycle_in_def 943 |
| 988–992 `check_well_founded_manifest` | Starts manifest cycle checking at the declaration applied to fresh arguments. | Ctype.newvar 991; Path.same 992; Ctype.newconstr 992 | — |
| 994–1002 `check_well_founded_decl` | Walks an instantiated declaration checking well-foundedness for each type expression. | Ctype.instance_declaration 1002 | — |
| 1006–1064 `check_recursion` | Checks regularity of parameterized recursive manifests by comparing recursive applications and expanding relevant intermediate abbreviations. | Ctype.repr 1014; Path.same 1019; Ctype.equal 1020; Ctype.newconstr 1024,1046; Env.find_type_expansion 1037; Ctype.instance_parameterized_type 1039,1060; Ctype.unify 1041; Ctype.instance_poly 1052; Btype.iter_type_expr 1054 | Parameters_differ 1024; Constraint_failed 1046 |
| 1066–1069 `check_abbrev_recursion` | Checks abbreviation regularity at the associated declaration location. | — | — |
| 1073–1074 `get_variance` | Reads accumulated variance or returns null. | — | — |
| 1076–1164 `compute_variance` | Propagates occurrence flags through type nodes, conjugating arrow domains and using full variance for mutable fields. | Ctype.repr 1079; Env.find_type 1103; Btype.mutability_repr 1130; Btype.row_repr 1136; Btype.row_field_repr 1139 | — |
| 1166–1168 `make` | Builds variance flags from positivity, negativity and injectivity. | — | — |
| 1170–1266 `compute_variance_type` | Computes occurrence variance from body roots, optionally checks declared requirements and constrained parameter propagation, and incorporates privacy and concreteness. | Btype.repr 1178; Btype.is_Tvar 1195,1208,1251,1259; Btype.newgenty 1199; Ctype.free_variables 1200; Ctype.repr 1217; Btype.snapshot 1223; Ctype.equal 1227; Btype.backtrack 1230; Btype.iter_type_expr 1238 | Bad_variance 1196,1237 |
| 1268–1268 `add_false` | Pairs immutable occurrence flags with argument types. | — | — |
| 1272–1275 `constrained` | Detects instantiated parameters or variables occurring in another parameter. | — | — |
| 1277–1282 `for_constr` | Collects tuple or inline record argument roots with mutability flags. | — | — |
| 1284–1312 `compute_variance_gadt` | Computes variance against constructor result arguments; rejects marked constrained anonymous positions. | Ctype.repr 1292,1295; Ctype.free_variables 1296 | Varying_anonymous 1305 |
| 1314–1317 `compute_variance_extension` | Computes GADT variance for extension parameters, args and return. | — | — |
| 1319–1358 `compute_variance_decl` | Dispatches abstract/open, variant/GADT and record variance, including manifest occurrences. | — | — |
| 1360–1362 `is_hash` | Tests for a leading hash in the identifier. | — | — |
| 1364–1364 `marked_as_immediate` | Reads the immediate attribute. | Builtin_attributes.immediate 1364 | — |
| 1366–1379 `compute_immediacy` | Computes immediacy from unboxed payload representation, nullary cases, abbreviation target or abstract attribute. | Ctype.get_unboxed_type_representation 1372; Ctype.maybe_pointer_type 1373,1377 | — |
| 1383–1428 `compute_properties_fixpoint` | Re-enters the group with candidate properties until variance unions and immediacies stabilize, then validates attributes and requirements. | Env.add_type 1393 | Bad_immediate_attribute 1420 |
| 1430–1431 `init_variance` | Seeds every parameter with null variance. | — | — |
| 1433–1437 `add_injectivity` | Converts syntactic variance marks into requirement triples (injectivity false). | — | — |
| 1441–1471 `check_duplicates` | Warns on repeated constructor or label names across the group, exempting ellipsis labels. | — | Duplicate_definitions 1452,1464 |
| 1474–1485 `name_recursion` | Redirects recursive occurrences in fixed private abbreviations through the declaration id. | Ctype.repr 1478; Btype.newty2 1479,1482; Ctype.deep_occur 1480; Btype.link_type 1482 | — |
| 1488–1682 `transl_type_decl` | Translates and checks the recursive or nonrecursive group (phase table below). | Ctype.init_def 1523; Ctype.begin_def 1524; Env.find_type 1536; Env.set_type_used_callback 1538; Env.mark_type_used 1543; Builtin_attributes.warning_scope 1552; Env.add_type 1584; Ctype.end_def 1595; Ctype.closed_type_decl 1622 | Variant_runtime_representation_mismatch 1508; Variant_spread_fail 1510; Unused_type_declaration 1529; Unbound_type_var 1623 |
| 1686–1793 `transl_extension_constructor` | Builds a fresh or rebound extension/exception constructor; checks rebound result, signature and privacy and reconstructs inline-record args. | Typetexp.find_constructor 1698; Env.mark_constructor 1703; Ctype.instance_constructor 1704; Ctype.instance_list 1707; Ctype.newconstr 1708,1709,1711; Ctype.unify 1713,1764; Ctype.free_variables 1718; Btype.newgenty 1718,1734,1738; Env.find_type 1729; Ctype.equal 1741; Ctype.instance_declaration 1762; Path.same 1774; Predef.path_exn 1774 | Rebind_wrong_type 1715; Rebind_mismatch 1743; Rebind_private 1746 |
| 1795–1799 `transl_extension_constructor` | Scopes extension constructor warnings. | Builtin_attributes.warning_scope 1797 | — |
| 1801–1892 `transl_type_extension` | Checks extensibility, privacy, arity and variance, unifies parameters, generalizes and checks constructors, then enters extensions. | Typetexp.reset_type_variables 1802; Ctype.begin_def 1803; Typetexp.find_type 1806; Ctype.unify_var 1845; Ctype.instance_list 1846; Ctype.end_def 1854; Ctype.generalize 1856,1859,1860; Btype.iter_type_expr_cstr_args 1859; Ctype.closed_extension_constructor 1865; Env.add_extension 1880 | Cannot_extend_private_type 1820; Not_extensible_type 1823; Extension_mismatch 1842; Unbound_type_var_ext 1867 |
| 1894–1896 `transl_type_extension` | Scopes type-extension warnings. | Builtin_attributes.warning_scope 1895 | — |
| 1898–1914 `transl_exception` | Translates a public extension of exn, generalizes, checks closure and adds it to the environment. | Typetexp.reset_type_variables 1899; Ctype.begin_def 1900; Predef.path_exn 1902; Ctype.end_def 1904; Btype.iter_type_expr_cstr_args 1906; Ctype.generalize 1906,1907; Ctype.closed_extension_constructor 1909; Env.add_extension 1913 | Unbound_type_var_ext 1911 |
| 1916–1925 `parse_arity` | Returns external arity and whether the input is a type constructor. | Ctype.get_arity 1917 | — |
| 1928–2003 `transl_value_decl` | Resolves the external before scheme translation; constructs regular/primitive value description and enters it with unused-value callback. | Typetexp.transl_type_scheme 1943; Env.is_in_signature 1953,1982; Env.enter_value 1990 | Null_arity_external 1975; Unused_value_declaration 1991 |
| 2005–2007 `transl_value_decl` | Scopes value declaration warnings. | Builtin_attributes.warning_scope 2006 | — |
| 2011–2106 `transl_with_constraint` | Translates a module with-type constraint using the original declaration, checking closure, annotation, recursion and properties before generalization. | Env.mark_type_used 2012; Typetexp.reset_type_variables 2013; Ctype.begin_def 2014; Ctype.instance_declaration 2017; Ctype.unify_var 2019; Typetexp.transl_simple_type 2025,2026,2040; Ctype.unify 2029; Ctype.closed_type_decl 2079; Ctype.end_def 2093 | Inconsistent_constraint 2032; deprecated 2053; Unbound_type_var 2081 |
| 2110–2134 `abstract_type_decl` | Creates a generalized boxed public abstract approximation of given arity. | Ctype.newvar 2112; Ctype.begin_def 2114; Ctype.end_def 2132 | — |
| 2136–2141 `approx_type_decl` | Allocates fresh ids and abstract arity-only approximations for a group. | — | — |
| 2146–2151 `check_recmod_typedecl` | Checks well-foundedness and regularity for paths involving recursive module ids. | Path.isfree 2149 | — |
| 2157–2167 `explain_unbound_gen` | Prints the first member containing an unbound variable, marking loops for alias printing. | Ctype.deep_occur 2159; Btype.newgenty 2162 | — |
| 2169–2171 `explain_unbound` | Formats a labelled occurrence for the generic unbound-variable reporter. | — | — |
| 2173–2199 `explain_unbound_single` | Locates the offending object field or variant case, falling back to the whole type. | Ctype.repr 2177; Ctype.flatten_fields 2179; Ctype.field_info 2183,2185; Btype.row_repr 2187; Btype.row_field_repr 2192; Btype.newgenty 2195,2196 | — |
| 2201–2203 `tys_of_constr_args` | Extracts argument types from tuple or inline-record arguments for diagnostics. | — | — |
| 2205–2405 `report_error` | Formats declaration errors including variance, rebind and runtime spread diagnostics. | Path.name 2246,2290,2301,2303; Ctype.repr 2260; Btype.newgenty 2266 | — |
| 2407–2410 `()` | Installs the declaration exception printer. | — | — |

### Nested helpers · compiler/ml/typedecl.ml

Named function search: `git grep -nE '^ +let (rec )?[a-z_]+ (env|loc|ty|vari|name|scstr|= function|$)' HEAD -- compiler/ml/typedecl.ml`; length selected by body, not distance to next top-level binding. 8 identified below; independent completeness count not checked. Calls and diagnostics are included at their own lines in the containing row.

| Lines | Helper | Operation and forms |
|---|---|---|
|177–208|mk|Checks a label's extra @as, translates its forced-poly type under warning scope and builds typed label metadata.|
|520–635|make_cstr|Processes the runtime tag and arguments; records spread members by name, substitutes original Types constructors for dummy members and builds typed wrappers.|
|935–980|check|Tracks parent sets per representative through children and one-step expansions, restarting ancestry at objects and rows.|
|1013–1054|check_regular|Compares recursive applications against original args; expands other group paths once per expansion chain.|
|1077–1162|compute_variance_rec|Propagates variance until a node's stored flags subsume incoming flags.|
|1216–1238|check|Compares constrained-parameter occurrence bounds against equal roots under a snapshot.|
|1530–1547|id_slots|Installs a recursive-use callback that accumulates dependencies while translating a member and marks them when used outside the group.|
|675–684|check_duplicates|Checks the expanded label list against a name set (10 body lines, included at the boundary).|

## 2. Group order · compiler/ml/typedecl.ml:1488–1682

**1 entry point / 1 traced**, `git grep -n '^let transl_type_decl ' HEAD -- compiler/ml/typedecl.ml`. Each row is a successive range of that one function.

|Lines|Iteration|Reads → writes or checks|
|---|---|---|
|1489–1511|group|Prepend abstract #row dummies for fixed rows; expand variant spreads against incoming env.|
|1513–1526|group|Fresh id per source; init level from current stamp, begin_def, fold enter_type into temp_env (conditional stubs, 67–103).|
|1528–1557|group → per declaration|Make recursive use slots; set current slot and translate in temp_env under declaration attributes. Shared record-as-object ref starts false. Per-item reset/begin_def, params and constraint syntax at 419–431; representation and kind at 432–729; manifest at 730–753; unify constraints, end_def, fix row and check cyclic abbrev at 756–778.|
|1558–1577|group|Collect inline-record definitions and put list on every Types declaration; expand dummy constructor arguments; clear slot; check duplicate names.|
|1578–1596|group|Resolve shapes using incoming env; fold translated declarations into newenv; recursive only: unify temp stubs against newenv. End group level then generalize all.|
|1598–1617|three group passes|Build id/location map; check each manifest at its own path, then all type expressions with group-path predicate, then abbreviation regularity.|
|1618–1625|group|Check closure on typed declarations; report first unbound variable.|
|1626–1649|group → variant|Check tag-field conflicts, read untagged/tag configuration and all constructors in newenv; fill pending layout in place.|
|1650–1654|two group passes|Validate manifest annotations in newenv; traverse constraints using source locations and shared object flag.|
|1655–1660|group|Redirect private fixed-row recursion through named id, return updated decl list.|
|1661–1672|group, iterative|Build variance requirements, start at null per parameter and false immediacy. At 1383–1428 re-enter all declarations in incoming env with candidate flags; union variance, recompute immediacy. Repeat only this computation if either vector changes. At stability validate immediate and variance requirements. Return final_env and declarations. Unboxed selection was earlier (432–466), not another fixpoint.|
|1673–1682|group|Check abbreviation/re-export coherence in final_env (928–929,901–926); replace typ_type in original typed records; return those records and final_env.|

## 3. compiler/ml/typetexp.ml

**52 source bindings / 52 rows** — `git grep -cE '^(let |and )' HEAD -- compiler/ml/typetexp.ml`. Includes shadowing wrappers, value bindings and printer registration. Lines below refer to this file. Forms are given at the operation, not a transitive call graph. Module references include passed functions and constants. Diagnostics are local sites, including warnings registered by callbacks; transitive diagnostics and exhaustive form reachability not checked.

| Lines · binding | Operation / forms | Module references · line | Error or warning · line |
|---|---|---|---|
| 61–61 `instance_list` | Specializes list instantiation to the empty environment. | Ctype.instance_list 61; Env.empty 61 | — |
| 65–85 `narrow_unbound_lid_error` | Narrows a missing dotted component to the failing prefix or alias/functor problem. | Env.lookup_module 68,78; Env.find_module 78; Env.scrape_alias 79 | Unbound_module 70; Illegal_reference_to_recursive_module 72; Access_functor_as_structure 81; Cannot_scrape_alias 83 |
| 87–96 `find_component` | Resolves a component with special handling for *predef* and recursive modules. | Env.initial_safe_string 91 | Illegal_reference_to_recursive_module 96 |
| 98–107 `find_type` | Looks up a type constructor and checks its deprecation. | Env.lookup_type 100; Env.find_type 104; Builtin_attributes.check_deprecated 105; Path.name 106 | Unbound_type_constructor 101 |
| 109–110 `find_constructor` | Resolves a single constructor name. | Env.lookup_constructor 110 | Unbound_constructor 110 |
| 111–113 `find_all_constructors` | Looks up all constructor candidates. | Env.lookup_all_constructors 112 | Unbound_constructor 113 |
| 114–115 `find_all_labels` | Looks up all field candidates. | Env.lookup_all_labels 115 | Unbound_label 115 |
| 117–124 `find_value` | Checks value name, resolves it and checks deprecation. | Env.check_value_name 118; Env.lookup_value 120; Builtin_attributes.check_deprecated 122; Path.name 123 | Unbound_value 120 |
| 126–130 `lookup_module` | Resolves a module with optional loading. | Env.lookup_module 128 | Unbound_module 129 |
| 132–136 `find_module` | Loads the module path and reads its declaration. | Env.find_module 134 | — |
| 138–145 `find_modtype` | Resolves a module type and checks deprecation. | Env.lookup_modtype 140; Builtin_attributes.check_deprecated 144; Path.name 144 | Unbound_modtype 141 |
| 147–149 `unbound_constructor_error` | Raises the narrowed constructor lookup error. | — | Unbound_constructor 149 |
| 151–153 `unbound_label_error` | Raises the narrowed label lookup error with optional receiver type. | — | Unbound_label 153 |
| 157–157 `transl_modtype_longident` | Stores the package module-type path translator callback. | — | — |
| 158–158 `transl_modtype` | Stores the module-type translator callback. | — | — |
| 160–188 `create_package_mty` | Sorts package constraints, rejects duplicates and folds them into nested with-type syntax. | — | Multiple_constraints_on_type 165 |
| 201–207 `variable_refs` | Allocates request-local tables for bound, universal and used variables. | — | — |
| 209–209 `type_variables` | Gets the current bound-variable table ref. | — | — |
| 210–210 `univars` | Gets the current universal binder list ref. | — | — |
| 211–211 `used_variables` | Gets the current used-variable table ref. | — | — |
| 213–216 `reset_type_variables` | Resets global level, reified variable numbering and bound parameters. | Ctype.reset_global_level 214; Ctype.reset_reified_var_counter 215 | — |
| 218–218 `narrow` | Saves global level and bound variables while increasing global level. | Ctype.increase_global_level 218 | — |
| 220–222 `widen` | Restores saved global level and bound parameters. | Ctype.restore_global_level 221 | — |
| 224–224 `strict_ident` | Tests ASCII letter or underscore. | — | — |
| 226–228 `validate_name` | Drops invalid names on fresh variables. | — | — |
| 230–230 `new_global_var` | Allocates a global-level variable with validated name. | Ctype.new_global_var 230 | — |
| 231–231 `newvar` | Allocates a current-level variable with validated name. | Ctype.newvar 231 | — |
| 233–264 `transl_type_param` | Creates a wildcard or named declaration parameter, rejecting underscore-prefixed and repeated names. | Env.empty 249 | Invalid_variable_name 249 |
| 266–270 `transl_type_param` | Applies parameter warning scope. | Builtin_attributes.warning_scope 269 | — |
| 272–272 `new_pre_univar` | Allocates a pre-universal as an ordinary fresh variable. | — | — |
| 274–276 `swap_list` | Reverses each adjacent pair in a trace. | — | — |
| 280–282 `transl_type` | Applies annotation warning scope before dispatch. | Builtin_attributes.warning_scope 281 | — |
| 284–588 `transl_type_aux` | Translates core-type syntax to typed syntax and graph nodes (arm table below). | Ctype.instance 308,310,400,417; Btype.is_optional 328; Predef.path_option 329; Ctype.newty 329,341,356,433,539,543,580; Ctype.unify_var 376,378,403,413,570; Btype.generic_level 378,562; Ctype.unify 378,450; Ctype.repr 378,488; Ctype.newconstr 386; Ctype.enforce_constraints 387; Ctype.newobj 393; Btype.proxy 418,559; Btype.log_type 421,424; Ctype.equal 448; Builtin_attributes.warning_scope 467; Ctype.expand_head 495; Btype.static_row 496,537; Btype.row_repr 497; Ctype.begin_def 547; Ctype.end_def 554; Ctype.generalize 555; Ctype.deep_occur 560; Btype.newgenty 569; Builtin_attributes.error_of_extension 588 | Unbound_type_variable 300; Invalid_variable_name 307; Type_arity_mismatch 371; Type_mismatch 384,389; Alias_type_mismatch 406,416; Constructor_mismatch 452; Present_has_conjunction 477; Unbound_type_constructor_2 500; Not_a_variant 501; Present_has_no_type 526; Cannot_quantify 565 |
| 590–591 `transl_poly_type` | Forces poly syntax before translating a field. | — | — |
| 593–674 `transl_fields` | Merges named and inherited object fields, preserves settable mutability and constructs an open or closed tail. | Ctype.equal 602; Ctype.unify 604; Builtin_attributes.warning_scope 621; Ctype.repr 630; Ctype.expand_head 634; Ctype.object_row_is_structurally_open 637; Btype.mutability_repr 642; Ctype.newty 657,664 | Method_mismatch 606; Opened_object 638; Unbound_type_constructor_2 650; Not_an_object 651 |
| 677–699 `make_fixed_univars` | Fixes variant rows ending in a universal and marks their either fields. | Ctype.repr 678; Btype.lowest_level 679; Btype.mark_type_node 680; Btype.row_repr 683; Btype.is_Tunivar 684; Btype.row_more 684; Btype.row_field_repr 693; Btype.iter_row 698; Btype.iter_type_expr 699 | — |
| 701–703 `make_fixed_univars` | Runs row fixing then unmarks traversed nodes. | Btype.unmark_type 703 | — |
| 705–734 `globalize_used_variables` | Reconciles used variables with globals and returns the deferred unification closure. | Btype.snapshot 710; Ctype.unify 713,732; Btype.backtrack 716; Btype.is_Tvar 721; Ctype.repr 721 | Unbound_type_variable 722; Type_mismatch 733 |
| 736–742 `transl_simple_type` | Clears annotation-local tables, translates, globalizes immediately and fixes universal rows. | — | — |
| 744–749 `transl_simple_type_delayed` | Translates extensibly, fixes rows and returns globalization work to the caller. | — | — |
| 751–757 `transl_type_scheme` | Opens an item level, translates a simple type, closes and generalizes. | Ctype.begin_def 753; Ctype.end_def 755; Ctype.generalize 756 | — |
| 764–777 `did_you_mean` | Prints a spelling hint if there are candidates. | — | — |
| 779–786 `super_spellcheck` | Builds candidates from an environment fold within the name's path. | — | — |
| 788–788 `spellcheck_value` | Offers value-name candidates. | Env.fold_values 788 | — |
| 790–798 `spellcheck` | Runs the generic spelling hint with names from a path-sensitive fold. | — | — |
| 800–800 `fold_descr` | Adapts a description fold to names. | — | — |
| 801–801 `fold_simple` | Adapts a name/path/description fold to names. | — | — |
| 803–803 `fold_constructors` | Extracts constructor names for suggestions. | Env.fold_constructors 803 | — |
| 804–804 `fold_labels` | Extracts label names for suggestions. | Env.fold_labels 804 | — |
| 805–805 `fold_modtypes` | Adapts module-type names for suggestions. | Env.fold_modtypes 805 | — |
| 807–1016 `report_error` | Formats annotation and lookup errors including contextual suggestions. | Env.fold_types 817; Env.empty 839,844; Ctype.instance 842,847; Btype.is_Tvar 876; Btype.is_Tunivar 877; Env.lookup_module 907; Env.fold_modules 938; Path.same 957,970; Predef.path_option 957; Predef.path_array 970 | — |
| 1018–1023 `()` | Installs printers for local and forwarded errors. | — | — |

### Mutable state · compiler/ml/typetexp.ml

**5 mutable slots / 5 rows**: `git grep -nE '^let transl_modtype.*ref|^  [a-z_]+_ref:.* ref;' HEAD -- compiler/ml/typetexp.ml`. The latter three belong to one request-local key (201–211), not process-wide tables. `git grep -n pre_univars HEAD -- compiler/ml/typetexp.ml` has no hit; new_pre_univar at 272 just calls newvar.

|Slot|Install / write|Read / reset|
|---|---|---|
|transl_modtype_longident|157 dummy; compiler/ml/typemod.ml:1815 assigns translator|578 package path; later resets not checked|
|transl_modtype|158 dummy; compiler/ml/typemod.ml:1816 assigns translator|575 narrowed package module type; later resets not checked|
|type_variables|204 empty; 254 parameter; 725 globalization; 222 restore|218 narrow saves table and raises global level; 250/254 and 719/725 lookup/update. 213–216 reset clears only this table, resets global level and reified counter.|
|univars|205 empty; 549–553 push explicit poly binders and restore|308 variable, 398 alias; 737/745 clear at start of simple/delayed translation.|
|used_variables|206 empty; 316–317,410–411 record local var/alias and location|310,400 lookup; 705–734 globalize reads, clears at 727 and returns pending unifications; 738/746 clear before simple/delayed. Immediate executes at 740; delayed returns closure at 749.|

### Annotation dispatch · compiler/ml/typetexp.ml:284–588

**11 source arms / 11 rows**: `git show HEAD:compiler/ml/typetexp.ml | sed -n '295,588p' | grep -c '^  | Ptyp_'`.

|Lines|Arm|Operation|
|---|---|---|
|296–303|any|new_pre_univar for Univars, unbound under Fixed, else newvar.|
|304–320|var|Validate name, instance universal or used variable, otherwise record fresh var and location.|
|321–352|arrow|Translate labelled params and result; optional wraps Predef.path_option; fixed arg reports error; build Tarrow with ordered params.|
|353–357|tuple|Translate all components; newty Ttuple.|
|358–390|constructor|find_type; replicate singleton wildcard for arity >1; check arity, translate args, instance_list parameters. unify_var except for nongeneric manifest where unify; enforce_constraints on constructed type.|
|391–393|object|transl_fields then newobj (593–674).|
|394–429|alias|Look up universal/used alias or prebind fresh variable; translate subterm, unify_var, swap trace on mismatch; name fresh proxy.|
|430–544|poly variant|For exact/upper/lower rows, closed controls row_closed, present filter chooses Rpresent vs Reither. Merge duplicate fields via equal/unify; translate inherited static rows via expand_head; validate present names; static tail nil else ordinary/pre-universal fresh tail.|
|545–571|poly|Push fresh named vars at inner level, translate, restore binders, end_def/generalize; occurring generic proxies become Tunivar, check escaping and build Tpoly.|
|572–586|package|create_package_mty fake; narrow, invoke module-type hook, widen; translate sorted constraints, invoke path hook, build Tpackage.|
|587–588|extension|Forward Builtin_attributes.error_of_extension.|

## 4. Qualified Ctype references

**32 distinct tokens / 32 rows**: `git grep -ohE "Ctype\.[a-z_']+" HEAD -- compiler/ml/{typedecl,typetexp}.ml | sort -u | wc -l`. D = compiler/ml/typedecl.ml, T = compiler/ml/typetexp.ml. Raw regex is not a call count: D1294 is commented out; field_info is a type. The unqualified operations imported at T24 are indexed separately in table 3. Last column is a same-name signature search (bodies, alternate names and functional equivalence not checked).

Scope key (D): D1524–1595 outer group level, including stub entry, callbacks, declaration translation and stub update. D421–765 nested item level includes parameter translation, GADT make_constructor and constraint unification; D765–790 back at group level. D1596 generalization precedes all checks through D1674, including fixpoint. Extension D1803–1854, exception D1900–1904 and with-constraint D2014–2093 each open their own level. Approximation D2114–2132. Diagnostic sites run from the registered reporter D2407–2410. T547–554 nested poly level, T555 onward post-generalization; scheme T753–755 encloses simple translation, T756 generalizes. Other external call contexts not checked.

|Token|Hits|Sites|tc exact fn (not checked)|
|---|---:|---|---|
| begin_def | 6 | D421, D1524, D1803, D1900, D2014, D2114 | compiler-rust/src/tc/level.rs:7:    pub fn begin_def(&mut self) { |
| closed_extension_constructor | 2 | D1865, D1909 | (no output) |
| closed_type_decl | 2 | D1622, D2079 | (no output) |
| cyclic_abbrev | 1 | D777 | (no output) |
| deep_occur | 2 | D1480, D2159 | compiler-rust/src/tc/unify.rs:1392:    pub fn deep_occur(&mut self, node: Ty, ty: Ty) -> bool { |
| end_def | 6 | D765, D1595, D1854, D1904, D2093, D2132 | compiler-rust/src/tc/level.rs:13:    pub fn end_def(&mut self) { |
| enforce_constraints | 2 | D815, T387 | (no output) |
| equal | 4 | D914, D1020, D1227, D1741 | compiler-rust/src/tc/canonical/normalize.rs:307:    pub(super) fn equal(&mut self, a: N, b: N) -> bool {; compiler-rust/src/tc/relate.rs:329:    pub fn equal(&mut self, rename: bool, left: &[Ty], right: &[Ty]) -> bool { |
| expand_head | 2 | D143, D1294 | compiler-rust/src/tc/expand.rs:1350:    pub fn expand_head(&mut self, ty: Ty, mode: ExpandMode) -> Result<Ty, Clash> { |
| extract_concrete_typedecl | 1 | D537 | (no output) |
| field_info | 2 | D2183, D2185 | (no output) |
| flatten_fields | 2 | D151, D2179 | compiler-rust/src/tc/canonical/normalize.rs:100:    pub(super) fn flatten_fields(&self, ty: N, out: &mut Vec<ObjectField>) -> N {; compiler-rust/src/tc/rows.rs:707:    pub fn flatten_fields(&mut self, fields: Ty, out: &mut Vec<FieldRef>) -> Ty { |
| free_variables | 3 | D1200, D1296, D1718 | compiler-rust/src/tc/canonical/normalize.rs:552:    pub(super) fn free_variables(&mut self, root: N, visited: &mut Marks, out: &mut Vec<N>) { |
| generalize | 8 | D795, D796, D799, D1856, D1859, D1860, D1906, D1907 | compiler-rust/src/tc/expand.rs:936:    pub fn generalize(&mut self, root: Ty) {; compiler-rust/src/tc/level.rs:73:    pub fn generalize(&mut self, root: Ty) { |
| get_arity | 1 | D1917 | (no output) |
| get_unboxed_type_representation | 1 | D1372 | (no output) |
| init_def | 1 | D1523 | (no output) |
| instance_constructor | 1 | D1704 | (no output) |
| instance_declaration | 3 | D1002, D1762, D2017 | (no output) |
| instance_list | 3 | D1707, D1846, T61 | (no output) |
| instance_parameterized_type | 2 | D1039, D1060 | (no output) |
| instance_poly | 2 | D822, D1052 | compiler-rust/src/tc/rows.rs:4744:    pub fn instance_poly(&mut self, fixed: bool, keep_names: bool, poly: Ty, vars: &mut Vec<Ty>) -> Ty { |
| matches | 1 | D818 | compiler-rust/src/tc/relate.rs:382:    pub fn matches(&mut self, ty: Ty, pattern: Ty) -> bool { |
| maybe_pointer_type | 2 | D1373, D1377 | (no output) |
| newconstr | 9 | D118, D328, D814, D992, D1024, D1046, D1708, D1709, D1711 | (no output) |
| newvar | 5 | D92, D111, D813, D991, D2112 | (no output) |
| repr | 11 | D321, D807, D907, D1014, D1079, D1217, D1292, D1295, D1478, D2177, D2260 | compiler-rust/src/tc/graph.rs:234:    pub fn repr(&mut self, ty: Ty) -> Ty { |
| reset_reified_var_counter | 1 | T215 | (no output) |
| try_expand_once_opt | 1 | D976 | (no output) |
| unify | 6 | D118, D761, D1041, D1713, D1764, D2029 | compiler-rust/src/tc/unify.rs:510:    pub fn unify(&mut self, left: Ty, right: Ty) -> Result<(), Clash> { |
| unify_var | 2 | D1845, D2019 | compiler-rust/src/tc/unify.rs:2159:    pub fn unify_var(&mut self, var: Ty, ty: Ty) -> Result<(), Clash> { |
| wrap_trace_gadt_instances | 1 | D983 | (no output) |

## 5. Current Rust checker: declaration groups, externals and annotations

**41 requested functions / 41 function rows**, plus 11 arm detail rows for transl_type (unify_param included there). One row per name, not per shadowing wrapper; compute_immediacy includes its attribute helper. D/T = compiler/ml/typedecl.ml and typetexp.ml. Rust paths relative to compiler-rust/src/types: M = typemod.rs, K = typecore.rs, C = ctype.rs. Inline ranges identify the implementing branch, not merely a reference to the OCaml name. These are source differences, not claims about observable behavior.

|OCaml · lines|Rust implementation · lines|What differs|
|---|---|---|
|enter_type D67–103|M17685–17781; M20169–20228|Nonrec-GADT check before begin_def, separate fixed-row loop and recursive placeholder loop, separate usage registration after entry; placeholders also store type_path.|
|update_type D105–119|M19007–19034; M20930–20966|Loops user ids, skips absent stub as well as absent manifest; synthesizes one trace pair if unify returns no nonempty trace.|
|is_fixed_type D122–136|M84–101,130–153 core_type_has_row_var/type_decl_is_fixed_type|Caller supplies manifest; alias recursion, private abstract check, open object/variant and closed variant with present list as in OCaml.|
|set_fixed_row D139–156|M4720–4802 set_fixed_row and helpers|Walk object tail directly instead of flatten_fields; static variant uses current-level nil, writes copied row after selecting tail; allocate constructor then copy its desc onto variable.|
|make_params D165–170|M210–268 translate_type_declaration_params; M20271–20326 group loop|Helper creates global vars and reports RepeatedParameter itself, wildcard becomes Ttyp_var(None). Signature group duplicates code with current-level vars, no per-param warning scope, and translates non-variable syntax instead of asserting.|
|transl_labels D172–231|M46–82 transl_decl_arg_type/transl_label_type; M20368–20437,20602–20673|Optionality handled while translating the individual label; force_poly after translation instead of before. Builds both label vectors in one loop; runtime name computed for each vector. Member attributes copied, not a warning_scope around each translation here.|
|transl_constructor_arguments D239–287|M20579–20681 signature variant loop; M18171ff structure inline records|Signature translates tuple or record args directly, no expand-labels or single-spread-as-object path between building record labels and returning CstrRecord.|
|make_constructor D307–331|M20571–20709|GADT saves level and takes parameter table then resets, checks result path and restores. Does not return the result argument vector; constructs expected type only on failure. Ordinary/GADT branch split by optional scope and per-arg closed flag.|
|transl_declaration D414–790|M17845–18943 structure; M20248–20887 signature|Warning on constraint-on-GADT before unboxed check rather than inside variant branch. Group begin_def rather than D421 per-item begin_def. Signature record spread failure calls reject_object_spread_with_record_field but still returns TypeRecord (20485–20511); structure sets object flag (18708). Signature copies spread source constructors immediately (20534–20560). Both set fixed row before unifying constraints (18794/18812,20780/20796), and compute/check immediacy before final group environment.|
|generalize_decl D794–799|M19036–19062; M20967–20980|Same per-decl order (params/kind/manifest); structure additionally generalizes detached environment-description roots in another pass.|
|check_constraints_rec D806–824|M7007–7070 check_constraints_rec|Looks up declaration itself (Pident/Pdot/Papply); on missing lookup skips enforce and still tries matches instead of Unavailable_type_constructor. Collects other children before traversal.|
|check_constraints D839–894|M7074–7154 check_constraints|Linear find per constructor rather than source-name index; missing source skips, inconsistent kinds/args ignored rather than asserted. zip truncates; singleton object case checks lengths, not ellipsis spelling. Missing parsed manifest skips rather than asserts.|
|check_coherence D901–926|M4637–4718 check_type_declaration_coherence|Same arity → equality → substituted inclusion order; explicit inclusion warning accumulator and escaped-result conversion. Missing target converted at lookup rather than catching Not_found around entire comparison.|
|check_abbrev D928–929|M19180ff,19240ff; M21101–21117,21155–21167|No standalone wrapper; loops call coherence and report inclusion warnings before propagating result. Signature uses variance_env made before the final variance rows were written.|
|check_well_founded D933–986|M6393–6540 check_well_founded|Adds surely_well_founded prewalk and skips parent-set tracking on proven path; collects children, one-step expansion returns Option. No outer snapshot/GADT-instance tracing or backtrack-on-Unify in this body.|
|check_well_founded_manifest D988–992|M6543–6563 check_well_founded_manifest|Same order, no difference seen: skip absent manifest, allocate fresh args, check own path.|
|check_well_founded_decl D994–1002|M6568–6584 check_well_founded_decl|Instances declaration then collects params, manifest, kind into a vector before checking, rather than calling through the iterator record.|
|check_recursion D1006–1064|M6252–6388 check_type_abbrev_recursion_regular/check_type_declaration_abbrev_recursion|Dedicated argument equality helper rather than Ctype.equal; explicitly gates expansion on privacy/constr row, checks length before zipping; mismatched arity also produces ConstraintFailed. Visited hash set rather than physical list.|
|check_abbrev_recursion D1066–1069|M6589–6629 check_type_declaration_abbrev_cycles|Wrapper folded into third group loop: zips ids/parser locations/internal decls rather than List.assoc; signature filters synthetic rows before this call (20999–21015).|
|compute_variance D1076–1164|C12517–12670 compute_variance_rec|Extra cutoff depth >100 before visited test. Missing parameter variance entries default MAY_INV. Variant reads raw row fields rather than row_repr/row_field_repr; no explicit Tsubst recursion in match.|
|compute_variance_type D1170–1266|C11883–11968 compute_variance_type; M4398–4526,4527–4632|Computation returns flags without check mode. Uses indexed requirements with defaults; checks on inferred/required variance and constrained parameters run separately in typemod.|
|compute_variance_gadt D1284–1312|C11841–11881 compute_variance_gadt; M4527ff|Non-constructor result falls back to decl params rather than assert; no Varying_anonymous check in compute function; checks separated from per-round inference.|
|compute_variance_decl D1319–1358|C11696–11839 compute_variance_decl|Abstract/open requirements indexed with fallback; GADT collects and unions rows by zip, empty accumulator defaults empty rather than assert. No validation mode.|
|compute_properties_fixpoint D1383–1428|M7156–7222 compute_type_variance_fixpoint|Variance only, null-seeded, union, at most 32 rounds; missing template returns empty; returns rows not final env. Immediacy not part of convergence, requirement checks run in callers.|
|compute_immediacy D1366–1379|M1126–1225 decl_attrs_mark_immediate/type_expr_is_immediate/compute_type_immediacy|Checks payload directly via constructor decl's immediate flag or closed variant fields, not get_unboxed_type_representation then maybe_pointer_type. Done inside translation (18827–18839,20816–20828); validates attribute there rather than at group stability.|
|check_duplicates D1441–1471|M4045–4136 check_type_declaration_duplicate_definitions and spread-name helper|Reads original syntax, reconstructs synthetic spread name from flattened path before comparison; OCaml traverses already-expanded declarations.|
|name_recursion D1474–1485|M9388–9406 with-constraint branch; M19111–19135 and M21049–21072 group transitions|Explicit redirect to own constructor on deep occurrence in with-constraint path. No corresponding group pass between check_constraints and variance in either cited group transition.|
|transl_type_decl D1488–1682|M17629–19276 Pstr_type; M20119–21171 transl_sig_type_declarations_with_ids_and_originals|Separate structure/signature group bodies rather than one returning declarations and env. Signature can reuse predeclared ids, translate with-constraint originals, builds synthetic row entries separately, duplicate check before inline-type propagation, copies decls into variance_env, excludes synthetic rows from recursion checks, returns just typed declarations. For reordered level/row/property operations see rows above.|
|transl_value_decl D1928–2007|M1364–1389 check_resolved_external; M17518–17627 Pstr_primitive; M16053ff signature|Checks already-resolved PrimitiveRepr (reserved inline name and PPX warnings) rather than invoking resolver here. Scheme operations inlined, explicit arity/intrinsic check; separate signature item, value usage registration, env insertion and typed value.|
|transl_exception D1898–1914|M16632–16954 transl_exception|Creates id before resetting/entering level. Builds fresh/rebound args, inline record declaration and constructor description itself; inline Types labels get empty attributes. Checks closure only in fresh/no-result arm, via typed args then internal args, rather than closed_extension_constructor for all. Registers usage and inserts constructor explicitly.|
|transl_type T280–588|K3158–4254 transl_type_inner|Match directly, typed records use EnvRef(0); no common per-core-type attribute warning scope here. Eleven arms below.|
|↳ any T296–303|K3170–3187|Fixed rejects, else fresh current var; no Univars policy branch; typed wildcard uses Ttyp_var(None).|
|↳ variable T304–320|K3189–3222|Univars then used then fresh; stores location in separate map, no policy branch for new_pre_univar.|
|↳ arrow T321–352|K3224–3265|Expands nary_arrow_args, converts labels and pools types; fixed arg gives dedicated error; optional wraps predef option before building arrow.|
|↳ tuple T353–357|K3267–3288|Collects typed and graph elements together; no >=2 assertion in this arm.|
|↳ constructor + unify_param T358–390|K3290–3393|Explicit note_type_use. Copies wildcard syntax by arity. Chooses unify_var before instance_list (OCaml after); same no-manifest/generic criterion. Swaps each trace pair; non-Unify error synthesizes pair or empty trace depending on stage.|
|↳ object T391–393,593–674|K3601–3852|Inline object-field translation; force-poly after translation; no per-field warning_scope, emulates OCaml hash order from insertion list. Adds incomplete-path predicate to inherited-type test. Unexpected inherited tail breaks rather than asserting.|
|↳ alias T394–429|K3395–3492|New alias branch adds occurs check; on occurrence removes used name, retries with named fresh var and can return PatternTypeClash instead of following unify_var/proxy rename path.|
|↳ variant T430–544|K3854–4135|Duplicate field always unifies temporary rows rather than testing equal first. No tag-attribute scope around argument translation. Extra incomplete-path check; non-present inherited unexpected field kept rather than assert. Reconstructs fold order; static nil replacement but no Univars-tail branch.|
|↳ poly T545–571|K3494–3599|Pushes generalized variables into result vector in order instead of prepend/reverse, sets universalized flag and records bound universal; final failed scope unification mapped to PatternTypeClash.|
|↳ package T572–586|K4137–4250|Sort then adjacent duplicate check; resolve module-type path and mark use before fake package translation and field translation, not via final path callback.|
|↳ extension T587–588|K4252|Returns builtin_extension_error instead of raising Error_forward.|
|transl_simple_type T736–742|K2685–2701,2809–2824 transl_type/transl_type_fixed/transl_type_with_options|Separate entry points. Run force then fix universal rows only if universalized flag set, not unconditional.|
|transl_simple_type_delayed T744–749|K2727–2743 transl_type_delayed|Registers forces before conditional row-fixing, takes globalize flag, returns force vector rather than closure.|
|transl_type_scheme T751–757|M17523–17532; M16053ff|No separate function here: reset, begin_def, transl_type, end_def, generalize inline on external.|
|new_global_var T230|context.rs:2887–2892 new_global_var|Counts allocations optionally, writes provided name at global level without validate_name wrapper.|
|newvar T231|context.rs:2877–2882 new_var|Counts optionally and creates current-level Tvar without validate_name.|
|reset_type_variables T213–216|K1741–1745 reset_type_variables|Same reset order (global level, reified counter, parameter map); per-context instead of domain-local table.|
|narrow T218|M20573–20578 inline GADT scope|Increases global level and takes entire map out before reset instead of saving persistent map.|
|widen T220–222|M20706–20709 inline GADT restore|Restores level then moves saved map back; no shared wrapper at call.|
|globalize_used_variables T705–734|K2826–2934 transl_type_globalized; K2707–2721 run_globalize_forces|Sort copied names, snapshot each lowering, append forces then consume reversed. Extra globalize=false path skips fresh global/snapshot; clears locations and univars too, including on fixed unbound error.|
|make_fixed_univars T677–703|K2756–2805 make_fixed_univars|Iterative work stack and external visit set; constructs a new fixed row, no mark/unmark pass. Call gated by flag rather than walking every translated type.|

## 6. Downstream declaration-field access index — semantic reader counts NOT DONE

**66 field definitions / 66 rows**. Search `git grep -nE '^ +(pub )?(val_|ld_|cd_|type_)[a-z_]+:' HEAD -- compiler/ml/types.ml compiler-rust/src/types/decl.rs`, OCaml restricted to value/type/label/constructor declaration ranges. ml lines = compiler/ml/types.ml; rs lines = compiler-rust/src/types/decl.rs. Counts are matching lines for `\.FIELD([^[:alnum:]_]|$)`, grouped by path. Each nonempty bucket gives one example. They include writes, homonymous fields and comments; they miss destructuring and derived descriptions. They are **not verified reader counts**. Runtime-layout consumption via derived description fields not checked.

|Definition|Matching lines (first hit)|
|---|---|
|ml:89 val_type|editor 3 (analysis/src/create_interface.ml:271); inclusion 5 (compiler/ml/includecore.ml:47); print 1 (compiler/ml/printtyp.ml:1072); expr 5 (compiler/ml/typecore.ml:2645)|
|ml:90 val_kind|genType 2 (compiler/gentype/translate_signature.ml:117); inclusion 2 (compiler/ml/includecore.ml:48); print 2 (compiler/ml/printtyp.ml:1074)|
|ml:91 val_loc|editor 9 (analysis/reanalyze/src/dead_value.ml:191); inclusion 6 (compiler/ml/includecore.ml:45); print 1 (compiler/ml/printtyped.ml:424); expr 5 (compiler/ml/typecore.ml:1970)|
|ml:92 val_attributes|editor 1 (analysis/src/process_cmt.ml:647); genType 3 (compiler/gentype/translate_signature.ml:5); inclusion 1 (compiler/ml/includecore.ml:46); print 1 (compiler/ml/printtyped.ml:425); expr 1 (compiler/ml/typecore.ml:5238)|
|ml:132 type_params|editor 3 (analysis/src/type_utils.ml:222); inclusion 9 (compiler/ml/includecore.ml:541); print 2 (compiler/ml/printtyp.ml:781); expr 6 (compiler/ml/typecore.ml:669)|
|ml:133 type_arity|inclusion 1 (compiler/ml/includecore.ml:565); expr 1 (compiler/ml/typecore.ml:2195)|
|ml:134 type_kind|editor 11 (analysis/reanalyze/src/collect_annotations.ml:77); genType 1 (compiler/gentype/translate_type_declarations.ml:357); print 7 (compiler/ml/error_message_utils.ml:199); inclusion 9 (compiler/ml/includecore.ml:73); expr 2 (compiler/ml/typecore_record_rest.ml:79)|
|ml:135 type_private|inclusion 5 (compiler/ml/includecore.ml:71); print 7 (compiler/ml/printtyp.ml:834); expr 1 (compiler/ml/typecore.ml:1759)|
|ml:136 type_manifest|editor 3 (analysis/reanalyze/src/dead_value.ml:381); inclusion 4 (compiler/ml/includecore.ml:74); print 4 (compiler/ml/printtyp.ml:783); layout 2 (compiler/ml/variant_layout.ml:68)|
|ml:137 type_variance|inclusion 1 (compiler/ml/includecore.ml:705); print 1 (compiler/ml/printtyp.ml:846)|
|ml:138 type_newtype_level||
|ml:139 type_loc|editor 3 (analysis/src/create_interface.ml:375); inclusion 5 (compiler/ml/includecore.ml:563)|
|ml:140 type_attributes|editor 1 (analysis/src/create_interface.ml:135); inclusion 1 (compiler/ml/includecore.ml:564); print 2 (compiler/ml/printtyp.ml:899); layout 1 (compiler/ml/variant_layout.ml:63)|
|ml:141 type_immediate|inclusion 1 (compiler/ml/includecore.ml:672)|
|ml:142 type_representation|genType 2 (compiler/gentype/translate_type_declarations.ml:12); inclusion 3 (compiler/ml/includecore.ml:599); print 5 (compiler/ml/printtyp.ml:865)|
|ml:143 type_shape|inclusion 1 (compiler/ml/includecore.ml:536); layout 2 (compiler/ml/variant_layout.ml:91)|
|ml:146 type_inlined_types|editor 1 (analysis/src/hover.ml:119); print 1 (compiler/ml/printtyp.ml:779)|
|ml:173 ld_id|editor 8 (analysis/reanalyze/src/dead_type.ml:28); genType 1 (compiler/gentype/translate_type_declarations.ml:60); inclusion 9 (compiler/ml/includecore.ml:466); print 1 (compiler/ml/printtyp.ml:975); layout 1 (compiler/ml/record_runtime.ml:23); expr 4 (compiler/ml/typecore.ml:3054)|
|ml:174 ld_runtime_name|genType 1 (compiler/gentype/translate_type_declarations.ml:58); print 1 (compiler/ml/printtyp.ml:976); layout 1 (compiler/ml/record_runtime.ml:21)|
|ml:183 ld_mutable|genType 1 (compiler/gentype/translate_type_declarations.ml:101); inclusion 1 (compiler/ml/includecore.ml:500); print 1 (compiler/ml/printtyp.ml:977); expr 2 (compiler/ml/typecore.ml:2100)|
|ml:184 ld_optional|editor 2 (analysis/src/create_interface.ml:292); inclusion 2 (compiler/ml/includecore.ml:502); print 1 (compiler/ml/printtyp.ml:969); expr 1 (compiler/ml/typecore.ml:3054)|
|ml:185 ld_type|editor 4 (analysis/src/completion_jsx.ml:228); inclusion 4 (compiler/ml/includecore.ml:479); print 4 (compiler/ml/printtyp.ml:586); expr 2 (compiler/ml/typecore_record_rest.ml:74)|
|ml:186 ld_loc|editor 1 (analysis/reanalyze/src/dead_value.ml:314)|
|ml:187 ld_attributes|editor 2 (analysis/src/process_cmt.ml:270); genType 1 (compiler/gentype/translate_type_declarations.ml:57)|
|ml:191 cd_id|editor 2 (analysis/reanalyze/src/dead_type.ml:34); print 2 (compiler/ml/error_message_utils.ml:704); inclusion 12 (compiler/ml/includecore.ml:404); expr 1 (compiler/ml/typecore.ml:768); layout 1 (compiler/ml/variant_layout.ml:120)|
|ml:192 cd_runtime_tag|print 1 (compiler/ml/printtyp.ml:955)|
|ml:195 cd_args|editor 1 (analysis/src/hover.ml:92); genType 1 (compiler/gentype/translate_type_declarations.ml:256); inclusion 5 (compiler/ml/includecore.ml:430); print 3 (compiler/ml/printtyp.ml:820); expr 1 (compiler/ml/typecore.ml:773); layout 2 (compiler/ml/variant_layout.ml:116)|
|ml:196 cd_res|editor 1 (analysis/src/hover.ml:98); genType 1 (compiler/gentype/translate_type_declarations.ml:341); inclusion 1 (compiler/ml/includecore.ml:427); print 3 (compiler/ml/printtyp.ml:821)|
|ml:197 cd_loc|editor 1 (analysis/src/process_cmt.ml:98); inclusion 1 (compiler/ml/includecore.ml:424); layout 2 (compiler/ml/variant_layout.ml:119)|
|ml:198 cd_attributes|inclusion 1 (compiler/ml/includecore.ml:425); layout 1 (compiler/ml/variant_layout.ml:228)|
|rs:22 val_type|editor 5 (compiler-rust/src/analysis/process_cmt.rs:268); genType 2 (compiler-rust/src/gentype/translate_signature_from_types.rs:164); inclusion 10 (compiler-rust/src/types/includemod.rs:150); print 2 (compiler-rust/src/types/printtyp.rs:1342); expr 8 (compiler-rust/src/types/typecore.rs:9389)|
|rs:24 val_kind|editor 1 (compiler-rust/src/analysis/reanalyze/dce.rs:873); genType 1 (compiler-rust/src/gentype/translate_type_expr_from_types.rs:584); inclusion 4 (compiler-rust/src/types/includemod.rs:1789); print 1 (compiler-rust/src/types/printtyp.rs:1345); expr 9 (compiler-rust/src/types/typecore.rs:10402)|
|rs:26 val_loc|editor 11 (compiler-rust/src/analysis/process_cmt.rs:258); genType 5 (compiler-rust/src/gentype/annotation.rs:499); inclusion 10 (compiler-rust/src/types/includemod.rs:859); expr 5 (compiler-rust/src/types/typecore.rs:1923)|
|rs:29 val_attributes|editor 5 (compiler-rust/src/analysis/process_cmt.rs:269); genType 9 (compiler-rust/src/gentype/annotation.rs:500); inclusion 2 (compiler-rust/src/types/includemod.rs:2639); expr 4 (compiler-rust/src/types/typecore.rs:8137)|
|rs:31 val_path|expr 2 (compiler-rust/src/types/typecore.rs:10020)|
|rs:79 type_params|genType 1 (compiler-rust/src/gentype/translate_signature_from_types.rs:19); inclusion 20 (compiler-rust/src/types/includemod.rs:2945); print 4 (compiler-rust/src/types/printtyp.rs:1013); expr 19 (compiler-rust/src/types/typecore.rs:3341)|
|rs:81 type_arity|inclusion 1 (compiler-rust/src/types/includemod.rs:3359); expr 6 (compiler-rust/src/types/typecore.rs:3307)|
|rs:83 type_kind|editor 6 (compiler-rust/src/analysis/hover.rs:198); genType 2 (compiler-rust/src/gentype/translate_signature_from_types.rs:23); inclusion 10 (compiler-rust/src/types/includemod.rs:2368); print 3 (compiler-rust/src/types/printtyp.rs:1060); expr 32 (compiler-rust/src/types/typecore.rs:2673); layout 1 (compiler-rust/src/types/variant_layout.rs:592)|
|rs:85 type_private|inclusion 6 (compiler-rust/src/types/includemod.rs:3391); print 7 (compiler-rust/src/types/printtyp.rs:1079); expr 13 (compiler-rust/src/types/typecore.rs:7323); layout 2 (compiler-rust/src/types/variant_layout.rs:999)|
|rs:87 type_manifest|editor 5 (compiler-rust/src/analysis/docgen.rs:663); genType 1 (compiler-rust/src/gentype/translate_signature_from_types.rs:43); inclusion 7 (compiler-rust/src/types/includemod.rs:1875); print 4 (compiler-rust/src/types/printtyp.rs:1015); expr 14 (compiler-rust/src/types/typecore.rs:2674); layout 3 (compiler-rust/src/types/variant_layout.rs:625)|
|rs:89 type_variance|inclusion 2 (compiler-rust/src/types/includemod.rs:3544); print 1 (compiler-rust/src/types/printtyp.rs:1091); expr 1 (compiler-rust/src/types/typecore.rs:22076)|
|rs:91 type_newtype_level|expr 2 (compiler-rust/src/types/typecore.rs:22077)|
|rs:93 type_loc|editor 2 (compiler-rust/src/analysis/process_cmt.rs:370); genType 2 (compiler-rust/src/gentype/translate_signature_from_types.rs:52); inclusion 9 (compiler-rust/src/types/includemod.rs:904); expr 5 (compiler-rust/src/types/typecore.rs:18103)|
|rs:95 type_attributes|editor 1 (compiler-rust/src/analysis/process_cmt.rs:360); genType 2 (compiler-rust/src/gentype/translate_signature_from_types.rs:53); inclusion 2 (compiler-rust/src/types/includemod.rs:3351); print 2 (compiler-rust/src/types/printtyp.rs:1163); expr 6 (compiler-rust/src/types/typecore.rs:6455); layout 2 (compiler-rust/src/types/variant_layout.rs:449)|
|rs:97 type_immediate|inclusion 1 (compiler-rust/src/types/includemod.rs:3527); expr 1 (compiler-rust/src/types/typecore.rs:22080)|
|rs:99 type_representation|genType 2 (compiler-rust/src/gentype/translate_signature_from_types.rs:38); inclusion 1 (compiler-rust/src/types/includemod.rs:3421); print 1 (compiler-rust/src/types/printtyp.rs:1119); expr 4 (compiler-rust/src/types/typecore.rs:16451)|
|rs:103 type_shape|inclusion 1 (compiler-rust/src/types/includemod.rs:3978); expr 1 (compiler-rust/src/types/typecore.rs:22082); layout 4 (compiler-rust/src/types/variant_layout.rs:546)|
|rs:105 type_inlined_types|editor 1 (compiler-rust/src/analysis/hover.rs:64); inclusion 3 (compiler-rust/src/types/includemod.rs:2950); print 1 (compiler-rust/src/types/printtyp.rs:1012); expr 1 (compiler-rust/src/types/typecore.rs:22084)|
|rs:108 type_path|inclusion 1 (compiler-rust/src/types/includemod.rs:1940); expr 6 (compiler-rust/src/types/typecore.rs:2676)|
|rs:154 type_name|genType 5 (compiler-rust/src/gentype/emit_js.rs:764); print 2 (compiler-rust/src/types/printtyp.rs:2421)|
|rs:304 ld_id|editor 7 (compiler-rust/src/analysis/process_cmt.rs:229); genType 1 (compiler-rust/src/gentype/translate_type_declarations.rs:205); inclusion 9 (compiler-rust/src/types/includemod.rs:3691); print 1 (compiler-rust/src/types/printtyp.rs:860); expr 16 (compiler-rust/src/types/typecore.rs:6460)|
|rs:307 ld_runtime_name|genType 1 (compiler-rust/src/gentype/translate_type_declarations.rs:203); print 1 (compiler-rust/src/types/printtyp.rs:861); expr 3 (compiler-rust/src/types/typecore.rs:21918)|
|rs:309 ld_mutable|genType 1 (compiler-rust/src/gentype/translate_type_declarations.rs:723); inclusion 1 (compiler-rust/src/types/includemod.rs:3734); print 1 (compiler-rust/src/types/printtyp.rs:862); expr 5 (compiler-rust/src/types/typecore.rs:7192)|
|rs:311 ld_optional|editor 3 (compiler-rust/src/analysis/process_cmt.rs:232); genType 1 (compiler-rust/src/gentype/translate_type_declarations.rs:730); inclusion 2 (compiler-rust/src/types/includemod.rs:3737); print 1 (compiler-rust/src/types/printtyp.rs:850); expr 6 (compiler-rust/src/types/typecore.rs:14893)|
|rs:313 ld_type|editor 4 (compiler-rust/src/analysis/hover.rs:195); genType 1 (compiler-rust/src/gentype/translate_type_declarations.rs:735); inclusion 9 (compiler-rust/src/types/includemod.rs:2791); print 4 (compiler-rust/src/types/printtyp.rs:851); expr 9 (compiler-rust/src/types/typecore.rs:434)|
|rs:315 ld_loc|editor 4 (compiler-rust/src/analysis/reanalyze/dce.rs:558); expr 3 (compiler-rust/src/types/typecore.rs:21927)|
|rs:317 ld_attributes|editor 4 (compiler-rust/src/analysis/process_cmt.rs:227); genType 2 (compiler-rust/src/gentype/translate_type_declarations.rs:201); expr 3 (compiler-rust/src/types/typecore.rs:21928)|
|rs:335 cd_id|editor 5 (compiler-rust/src/analysis/process_cmt.rs:310); inclusion 14 (compiler-rust/src/types/includemod.rs:2374); print 1 (compiler-rust/src/types/printtyp.rs:1206); expr 8 (compiler-rust/src/types/typecore.rs:4586); layout 2 (compiler-rust/src/types/variant_layout.rs:731)|
|rs:337 cd_runtime_tag|print 2 (compiler-rust/src/types/printtyp.rs:1220); expr 1 (compiler-rust/src/types/typecore.rs:21984); layout 1 (compiler-rust/src/types/variant_layout.rs:900)|
|rs:339 cd_args|editor 5 (compiler-rust/src/analysis/hover.rs:207); genType 1 (compiler-rust/src/gentype/translate_type_declarations.rs:512); inclusion 8 (compiler-rust/src/types/includemod.rs:2833); print 4 (compiler-rust/src/types/printtyp.rs:1064); expr 5 (compiler-rust/src/types/typecore.rs:4592); layout 2 (compiler-rust/src/types/variant_layout.rs:723)|
|rs:341 cd_res|editor 3 (compiler-rust/src/analysis/hover.rs:217); genType 1 (compiler-rust/src/gentype/translate_type_declarations.rs:612); inclusion 3 (compiler-rust/src/types/includemod.rs:2834); print 3 (compiler-rust/src/types/printtyp.rs:1065); expr 5 (compiler-rust/src/types/typecore.rs:21992)|
|rs:343 cd_loc|editor 4 (compiler-rust/src/analysis/process_cmt.rs:341); inclusion 2 (compiler-rust/src/types/includemod.rs:3881); expr 5 (compiler-rust/src/types/typecore.rs:16477); layout 3 (compiler-rust/src/types/variant_layout.rs:728)|
|rs:345 cd_attributes|editor 3 (compiler-rust/src/analysis/process_cmt.rs:312); inclusion 2 (compiler-rust/src/types/includemod.rs:3879); expr 1 (compiler-rust/src/types/typecore.rs:21995)|
|rs:1107 cd_args|editor 5 (compiler-rust/src/analysis/hover.rs:207); genType 1 (compiler-rust/src/gentype/translate_type_declarations.rs:512); inclusion 8 (compiler-rust/src/types/includemod.rs:2833); print 4 (compiler-rust/src/types/printtyp.rs:1064); expr 5 (compiler-rust/src/types/typecore.rs:4592); layout 2 (compiler-rust/src/types/variant_layout.rs:723)|
|rs:1111 cd_id|editor 5 (compiler-rust/src/analysis/process_cmt.rs:310); inclusion 14 (compiler-rust/src/types/includemod.rs:2374); print 1 (compiler-rust/src/types/printtyp.rs:1206); expr 8 (compiler-rust/src/types/typecore.rs:4586); layout 2 (compiler-rust/src/types/variant_layout.rs:731)|
|rs:1112 cd_args|editor 5 (compiler-rust/src/analysis/hover.rs:207); genType 1 (compiler-rust/src/gentype/translate_type_declarations.rs:512); inclusion 8 (compiler-rust/src/types/includemod.rs:2833); print 4 (compiler-rust/src/types/printtyp.rs:1064); expr 5 (compiler-rust/src/types/typecore.rs:4592); layout 2 (compiler-rust/src/types/variant_layout.rs:723)|

**Representation carried alongside the fields.** In compiler/ml/types.ml:152–170 a variant carries a layout_ref, a record a record_representation, and an inlined record a constructor_reference. In compiler-rust/src/types/decl.rs:246–267 the layout is the second TypeVariant member; 272–289 distinguishes array/regular/unboxed/inlined/extension records, with the inlined case referencing the enclosing constructor. At 415–420 an ordinary constructor carries a ConstructorReference, an extension its Path.

## 7. New checker: entering, resolving and publishing declarations

**30 operations / 30 API rows** (selected declaration path; lines relative to compiler-rust/src/tc). Costs in this table are the source comments' costs, not measurements.

|Signature · source|Documented cost|Caller contract and result|
|---|---|---|
|expand.rs:155–210 TypeTable::from_segment(segment: &Segment) -> TypeTable|O(paths + decls + strings) per doc; private declaration_row 212–266 also walks arity.|Supply valid signature pools. One row per path, not per spelling: join an own declaration by binder scope or own-unit dotted name. Other paths get ABSTRACT. Copies upper bits; parameter/body roots refer to one item template. Calls mark_manifests last.|
|expand.rs:268–324 mark_manifests(&mut self, segment: &Segment)|O(rows + manifest template nodes), no allocation.|All rows including later group members must exist; matching segment template nodes, slots and descriptor extras. ORs INHERITS/OPEN_ROW, skips aliases/no manifest.|
|expand.rs:442–449 info(&self, type_index: u32) -> TypeInfo|O(1), bounds test and one 16-byte load.|Out of range returns ABSTRACT, not an error or definition insertion.|
|expand.rs:341–357 upper(&self, type_index: u32, parameter: u32) -> Option<(bool,bool)>|O(1), two bounds tests and two loads.|If variance range exists caller needs valid parameter; reads MAY_POS/MAY_NEG. Missing range → None.|
|expand.rs:326–339 may_occur(&self, type_index: u32, parameter: u32) -> bool|Same O(1) cost.|Same indexing precondition. Missing range → true (do not prune the walk).|
|expand.rs:388–392 set_local(&mut self, type_index: u32)|O(1), one bounds test and byte written.|Existing row only; marks a bare identifier local to the unit being checked, not determined by from_segment.|
|expand.rs:394–398 set_predefined(&mut self, type_index: u32)|O(1), one bounds test and byte written.|Existing row only; caller knows which types are predefined.|
|template.rs:422–512 Graph::capture(&mut self, root: Ty) -> Template|O(generic nodes + edges + repr links); new forwarding rows linear over unit.|Valid local graph root. Copies generic portion (VAR/CONSTR/TUPLE/ARROW at 413–416); stops at nongeneric roots, preserves sharing, clears constructor memo. Recapture after changing scheme or generalizing an external.|
|template.rs:514–542 Graph::instance(&mut self, template: Template) -> Ty|O(template nodes + slots + externals + links).|Matching graph/pools; each use gets fresh generic nodes without names. Zero-node root stays external and must still be nongeneric.|
|publish.rs:164–181 Segment::graph(&self) -> Graph|O(nodes + slots + template pools), one bulk allocation per nonempty pool.|Use this worker graph for this segment's templates, with its absolute local prefix.|
|publish.rs:5–78 publish(graph: Graph, roots: &[Ty], items: Segment) -> Segment|O(sum captured scheme nodes/edges + shared nodes/edges + graph capacity).|Consumes graph. Caller supplies metadata, sorted export tables, absolute constructor paths, digest and payloads indexing roots, with graph/template pools empty. Clears local captures, captures roots, forwards shared externals, fills graph/template pools. Does NOT create declarations or member metadata.|
|name_table.rs:57–88 NameTable::intern(&mut self, text: &str) -> Name|One hash/probe; new text copied once amortized.|Use worker interner; <2^29 names, byte span fits u32.|
|name_table.rs:90–105 NameTable::find(&self, text: &str) -> Option<Name>|One hash/probe, no write.|Looking up a name does not intern it or select namespace.|
|scope.rs:114–128 BinderKind::namespace(self) -> Namespace|O(1).|Let/Variable/External → Value, Type → Type, Constructor/Extension → Constructor, Label → Label.|
|scope.rs:56–65 Key::new(name: Name, namespace: Namespace) -> Key|O(1).|Use interned name in correct namespace, encoded name shifted left 3 plus namespace.|
|scope.rs:493–501 Scopes::new() -> Scopes|O(1).|Starts with no current scope; enter before binding/lookup.|
|scope.rs:505–521 enter(&mut self) -> u32|O(1), no counted step.|Inherits parent's opened layers, saves log mark.|
|scope.rs:164–179 Binders::push(&mut self, key: Key, payload: u32, loc: u32, kind: BinderKind) -> Binder|Amortized O(1), one step.|Payload supplied by caller: Ty for value/external, TypeTable index for type, member row for label/constructor (88–102). Location is unit handle; <2^30 binders. Does not bind.|
|scope.rs:547–572 Scopes::bind(&mut self, binder: Binder)|Amortized O(1), one step.|Current scope, pushed binder, key from own interner. Binder not older than visible layer; updates previous/head/log.|
|scope.rs:574–580 head(&self, key: Key) -> u32|One step, one load.|Bare head only, ignores opens; NONE on miss.|
|scope.rs:833–842 find(&self, key: Key) -> Option<Found>|One head step, one search per younger visible layer until hit; no allocation/write.|Entered scope; returns resolution and layer, not a type graph node. Local resolution indexes binder arrays.|
|scope.rs:863–911 candidates(&self, key: Key, out: &mut Vec<Found>)|One step/candidate plus search per layer; no allocation with capacity.|For overloaded labels/constructors, appends (does not clear) all candidates merged by age.|
|scope.rs:653–668 table_from(&mut self, members: &[(Key,Binder)]) -> TableId|O(n log n) comparisons, n steps.|Local module member table; supply candidate order among equal keys, stable sort preserves it.|
|scope.rs:582–586 log_mark(&self) -> u32|O(1).|Save at start of structure for seal.|
|scope.rs:670–701 seal(&mut self, from: u32) -> TableId|O(n log n) comparisons, n steps over log suffix.|Before leaving scope; keeps only current value/type head but every label/constructor, youngest first.|
|scope.rs:703–725 open(&mut self, table: TableId, loc: u32, root: u32, flags: u32) -> u32|O(1), no step.|Entered scope and valid table; adds layer marked with binder count.|
|scope.rs:727–752 search(&self, table: TableId, key: Key) -> Option<u32>|At most floor(log2 n)+1 steps, no allocation.|Valid sorted local/imported table; returns first matching member row (not binder id).|
|names.rs:397–466 lookup_path(&mut self, ns: Namespace, path: &[Name], modules: &mut Vec<Found>, source: &mut dyn UnitSource) -> Result<Found,PathError>|One step per component plus searches and alias steps.|Nonempty interned path. Module prefixes, requested namespace at leaf; clears/populates modules for caller's use tracking; permits unit lookup for unbound first module.|
|names.rs:468–488 candidates_in(&self, table: TableId, key: Key, out: &mut Vec<Found>)|One search plus one step per candidate.|Qualified labels/constructors: append consecutive equal-key members in candidate order.|
|scope.rs:523–532 leave(&mut self)|O(bindings in scope), one step per binding.|Must have entered; restores previous heads from undo log and parent's opens.|

**Segment metadata (bytes, not graph nodes).** segment.rs:149–155 pins the hot sizes; the row macro at 230–237 checks cold sizes. ExportItem (12) is name:u32, payload:u32, kind:ExportKind; ChildTable (8) is start,len (17–32). TypeDecl (32): kind:u8 enum, flags:u8, arity:u16, then u32 params, manifest, members, member_len, path, loc, variance (34–59). TypeDetailsRow (48): parameter_roots, variance, attributes, inlined_records ranges; representation, shape, newtype_level, scope_level u32 (348–353). MemberDecl (16): name,args,tag_or_pos,flags u32 (61–69). For a label, args indexes LabelRow (28): ident,runtime_name,ty,attributes range,loc,mutable,optional (367–370). For a variant constructor it indexes ConstructorRow (28): ident,runtime_tag,arguments,result,attributes range,loc; arguments selects tuple/record range (372–379). ValueRow (24): ty,primitive,attributes range,loc,path; SignatureItemRow (12) links ident/declaration/kind/status (319–326). These are not produced by calling publish on a bare graph: bridge/from_old.rs:1346–1361 writes the value root and primitive or NONE; 1363–1468 writes parameter roots/variance and aligned hot/cold type rows. For labels/constructors it writes index in declaration order and mutability/optional or runtime-tag/result flags, exports their MemberDecl indices; detailed rows at 1482ff. publish.rs:67–77 only installs type graph storage.

**Own declarations today.** An entered scope can already hold all four namespaces independently, even before publication: binder payloads are type indices, member indices or value types, not a name lookup in a segment (scope.rs:88–102,146–179,547–572). It can resolve locals and overloaded members, seal a module table, and resolve qualified paths (scope.rs:670–701,833–911; names.rs:404–466). A worker graph can capture and instantiate a generalized scheme (template.rs:422–530). The declaration and export formats exist, with the old-checker bridge as a concrete writer (bridge/from_old.rs:1346–1468). In from_segment, “own” means *the signature of the segment supplied*: a path matching that signature gets its data, other paths are abstract, and scope is zero (expand.rs:155–209); that is not registration of a new source declaration in a live group.

**Missing for a unit under check.** No public add-declaration operation in the TypeTable impl (expand.rs:154–450). from_segment pushes rows; its private declaration_row consumes a completed segment, appends roots/manifest and returns TypeInfo, it does not bind a source name. Local/constrained/injective metadata are caller responsibilities (expand.rs:121–151,388–398); binders carry supplied payloads, and publish requires metadata already built. CHECKER_REWRITE.md:2466–2471: “R3b fills it from a segment for the harness; R4 and R5a fill it for a unit being checked.” The missing connection specified at 1696–1708 is to enter binders for the group, translate declarations/annotations, check properties/layout and supply those rows/templates. The two different indexes (per-path TypeInfo for the kernel versus TypeDecl in the published signature) must not be read as the same pool (2466–2470).

### Explicit R5a references

36 matching lines / all matching lines with 3 context lines: `git grep -n -C3 R5a HEAD -- compiler-rust/docs/CHECKER_REWRITE.md compiler-rust/src/tc`. Grouped by source (task, representation, packages and local declarations); context is literal, not a new requirement.

```text
compiler-rust/docs/CHECKER_REWRITE.md-1365-| R2 | `tc/segment.rs`, `tc/publish.rs`, `tc/bridge/{from_old,to_old}.rs` for signatures; the canonical signature printed from a segment | Nothing yet | 3,000 | for every unit of both corpora: `to_old(from_old(g))` and `g` print the same canonical signature, with shared-node numbers | publication of a segment from an old graph costs at most what `publish_signature` costs today (1.34% of the application) | R1 | yes |
compiler-rust/docs/CHECKER_REWRITE.md-1366-| R3 | `tc/unify.rs`, `tc/expand.rs`: unification with every case of `ctype.rs`, expansion and its memo, `moregeneral`, `equal`, subtyping; the simple-abbreviation memo and the copy-time nullary `find_repr` lookup in general copies and template instances | Nothing yet | 6,000 | differential property test: random graphs converted both ways, the same operations on both, canonical forms and failures equal; the `checker_identity_*` shapes as unit tests on the new graph | kernel operations with abbreviations added, reported | R1, R2 | no |
compiler-rust/docs/CHECKER_REWRITE.md-1367-| R4 | `tc/scope.rs`, `tc/names.rs`: binders, scopes, open layers over export tables, path resolution, usage bits, lookup-time warnings | `types/env_log.rs`, `types/env_log_tests.rs` (4,466 lines: the binding log P6 built and did not switch on) | 3,000 | step counts at 10,000 binders and 10,000 nested scopes; a differential test of lookups against `Env` on every identifier of both corpora in `both` mode | lookup by name at most 80 instructions, by binder at most 10, in the crate's bench | R2 | no |
compiler-rust/docs/CHECKER_REWRITE.md:1368:| R5a | `tc/decl.rs`, `tc/walk/typetexp.rs`: type declarations (records, variants, abbreviations, abstract, externals), annotations | Nothing yet | 4,000 | `both` mode on declaration-only units | - | R3, R4 | no |
compiler-rust/docs/CHECKER_REWRITE.md:1369:| R5b | `tc/walk/`: the core expression language on the success path, patterns, `tc/exhaust.rs`, `tc/rows.rs`; structures, aliases and opens in `tc/module.rs` | Nothing yet | 9,000 | step counts at 10,000 for sequences, applications, record fields, match cases | - | R5a | no |
compiler-rust/docs/CHECKER_REWRITE.md-1370-| R5c | The driver takes the new road for units that are not declined; `to_old` for rows (typed tree for the backend); `RESCRIPT_CHECKER=new` works | The ratchet entries of every unit now covered | 2,500 | the oracle, first time on real units | type checking of the covered units of the test project at most 60% of the old checker's instructions for the same units, the bridge included | R5b | no |
compiler-rust/docs/CHECKER_REWRITE.md-1371-| R6a..R6f | One family each, each with its `Declined` reasons: (a) labelled and optional arguments, JSX; (b) polymorphic variants, objects, rows; (c) GADTs, existentials, locally abstract types; (d) functors, module types, `include`, first-class and recursive modules; (e) exceptions, `async`, dicts, unboxed and untagged variants, coercions; (f) interface files and signature inclusion (`tc/include.rs`) | The `Declined` variants of the family and their ratchet rows | 2,000 to 5,000 each | the oracle; the family's `super_errors` fixtures still fail (through the old checker) | the declined count of the family goes to 0 on both corpora; instructions per line of type checking reported | R5c | first of each kind no, then yes |
compiler-rust/docs/CHECKER_REWRITE.md-1372-| R6g | Derived items (3.9): `tc/derived.rs`, a port of `types/derived.rs::discharge` onto templates, member declarations and scopes, with the per-item fallback to the general form; the binding and obligation tables; `to_old` for them | `Declined::DerivedItem` and its ratchet rows | 1,200 | `RESCRIPT_DERIVED_PATH=check` builds `tests/ppx_spice` with no difference under `RESCRIPT_CHECKER=new`; the 14 fixtures of `tests/build_tests/super_errors_derived` give their expected files; the oracle | declined units with a plan go to 0 on every corpus; a discharge is at most 3 steps an obligation and 2 a skeleton node at 10,000 | R5c, and R6a for labelled arguments in skeletons | yes |
--
compiler-rust/docs/CHECKER_REWRITE.md-1690-use (CHECKER_REWRITE 2.4 idea 5).
compiler-rust/docs/CHECKER_REWRITE.md-1691-```
compiler-rust/docs/CHECKER_REWRITE.md-1692-
compiler-rust/docs/CHECKER_REWRITE.md:1693:### 6.6 R5a: declarations and annotations
compiler-rust/docs/CHECKER_REWRITE.md-1694-
compiler-rust/docs/CHECKER_REWRITE.md-1695-```text
compiler-rust/docs/CHECKER_REWRITE.md:1696:Task R5a: type declarations, externals and type annotations.
compiler-rust/docs/CHECKER_REWRITE.md-1697-
compiler-rust/docs/CHECKER_REWRITE.md-1698-End state:
compiler-rust/docs/CHECKER_REWRITE.md-1699-- src/tc/decl.rs: a recursive group is entered (binders for all), then
--
compiler-rust/docs/CHECKER_REWRITE.md-2254-Packages are R3p and not part of R3g: no generated case can judge them
compiler-rust/docs/CHECKER_REWRITE.md-2255-(the differential program has no module types), their one caller is an
compiler-rust/docs/CHECKER_REWRITE.md-2256-arm that is already wired, and they ask the declarations three questions
compiler-rust/docs/CHECKER_REWRITE.md:2257:that R5a answers. R3h was not started in this turn.
compiler-rust/docs/CHECKER_REWRITE.md-2258-
compiler-rust/docs/CHECKER_REWRITE.md-2259-State after the sixth skeleton turn (trunk `61f7f41292`). Merged: every
compiler-rust/docs/CHECKER_REWRITE.md-2260-slice above R3h in the table, R3g and R3p included (built as designed;
--
compiler-rust/docs/CHECKER_REWRITE.md-2467-  is a `paths` row (bridge/from_old.rs), not a `TypeDecl` index, and
compiler-rust/docs/CHECKER_REWRITE.md-2468-  `TypeDecl` rows exist only for the unit's own declarations. Unification
compiler-rust/docs/CHECKER_REWRITE.md-2469-  reads `expand::TypeTable`, a dense table by type index (16 bytes a row).
compiler-rust/docs/CHECKER_REWRITE.md:2470:  R3b fills it from a segment for the harness; R4 and R5a fill it for a
compiler-rust/docs/CHECKER_REWRITE.md-2471-  unit being checked.
compiler-rust/docs/CHECKER_REWRITE.md-2472-- *"The memo as slot 0 of a constructor's list."* True for a constructor
compiler-rust/docs/CHECKER_REWRITE.md-2473-  with arguments. A nullary constructor's memo is shared by all nodes of
--
compiler-rust/docs/CHECKER_REWRITE.md-2509-  expansion of a type with constrained parameters.
compiler-rust/docs/CHECKER_REWRITE.md-2510-- *Subtyping.* The coercions ReScript adds read a declaration's labels and
compiler-rust/docs/CHECKER_REWRITE.md-2511-  constructors (types/ctype.rs:6644, `subtype_concrete_typedecls`; 5218,
compiler-rust/docs/CHECKER_REWRITE.md:2512:  variant to primitive). Member tables do not exist before R5a. R3j builds
compiler-rust/docs/CHECKER_REWRITE.md-2513-  `subtype_rec` without them; they move to R6e, whose row in 5.3 already
compiler-rust/docs/CHECKER_REWRITE.md-2514-  lists coercions.
compiler-rust/docs/CHECKER_REWRITE.md-2515-- *Node kinds.* R1's graph has five tags. Objects, fields, rows, universal
--
compiler-rust/docs/CHECKER_REWRITE.md-2523-  harness reported it on its first run; it prints no names until R3b, whose
compiler-rust/docs/CHECKER_REWRITE.md-2524-  first commit makes the two R1 functions write no name
compiler-rust/docs/CHECKER_REWRITE.md-2525-  (`instance_drops_variable_names`). A `keep_names` instance
compiler-rust/docs/CHECKER_REWRITE.md:2526:  (ctype.ml:982) is added by the slice that first needs it (R5a).
compiler-rust/docs/CHECKER_REWRITE.md-2527-- *A type written through a module alias.* OCaml expands it to a node of
compiler-rust/docs/CHECKER_REWRITE.md-2528-  the target path and does not memorize that (ctype.ml:1211-1214). The old
compiler-rust/docs/CHECKER_REWRITE.md-2529-  checker memorizes it: the probe of decision 3 shows `N.t` shared. The new
--
compiler-rust/docs/CHECKER_REWRITE.md-4341-      designed in R3 puts a frozen handle in a child list; `Extras` rows
compiler-rust/docs/CHECKER_REWRITE.md-4342-      name children by slot, and `from_segment` copies rows, not nodes. It
compiler-rust/docs/CHECKER_REWRITE.md-4343-      stays with the slice that first shares a segment's nodes without
compiler-rust/docs/CHECKER_REWRITE.md:4344:      copying them (R5a at the earliest).
compiler-rust/docs/CHECKER_REWRITE.md-4345-    - *The old checker is not the judge everywhere.* Decisions 12 and 13
compiler-rust/docs/CHECKER_REWRITE.md-4346-      list seeds where it departs from ctype.ml. A slice whose differential
compiler-rust/docs/CHECKER_REWRITE.md-4347-      test differs must read the OCaml arm before it follows either side.
--
compiler-rust/docs/CHECKER_REWRITE.md-4540-      its rest (the last field of an open row), one pass over the
compiler-rust/docs/CHECKER_REWRITE.md-4541-      template's nodes, computed once by whoever makes the caller's row.
compiler-rust/docs/CHECKER_REWRITE.md-4542-      R3 has two callers: an expansion (`TypeInfo` flag `OPEN_ROW`, set in
compiler-rust/docs/CHECKER_REWRITE.md:4543:      the pass of `mark_manifests`) and the harness (per value). R5a's
compiler-rust/docs/CHECKER_REWRITE.md-4544-      binders and imported values compute it where they are made. The
compiler-rust/docs/CHECKER_REWRITE.md-4545-      general copy (`Checker::copy`) has no template: it runs the pass
compiler-rust/docs/CHECKER_REWRITE.md-4546-      when the graph has any descriptor row.
--
compiler-rust/docs/CHECKER_REWRITE.md-4589-    - *Names are ordered by text* in `flatten_fields` only; everywhere
compiler-rust/docs/CHECKER_REWRITE.md-4590-      else a name is its index. `Extras::names` holds the text; for a
compiler-rust/docs/CHECKER_REWRITE.md-4591-      graph made from a segment it is a copy of the segment's strings.
compiler-rust/docs/CHECKER_REWRITE.md:4592:      R5a decides whether a unit being checked fills it from the worker's
compiler-rust/docs/CHECKER_REWRITE.md-4593-      name table or `Extras` borrows that table; nothing in R3 depends on
compiler-rust/docs/CHECKER_REWRITE.md-4594-      which.
compiler-rust/docs/CHECKER_REWRITE.md-4595-    - *The occurrence tests.* `occur_rec` does not enter an object
--
compiler-rust/docs/CHECKER_REWRITE.md-4703-    compiler differ on it, or as a syntax fix upstream; it is noted for a
compiler-rust/docs/CHECKER_REWRITE.md-4704-    later check with both compilers.
compiler-rust/docs/CHECKER_REWRITE.md-4705-32. **Where the text of a field name comes from while a unit is checked
compiler-rust/docs/CHECKER_REWRITE.md:4706:    is R5a's decision** (the worker's name table, or a copy in
compiler-rust/docs/CHECKER_REWRITE.md-4707-    `Extras::names`). Nothing in R3 depends on which.
compiler-rust/docs/CHECKER_REWRITE.md-4708-33. **A chain through n distinct abbreviations costs a walk of up to n
compiler-rust/docs/CHECKER_REWRITE.md-4709-    rows per copy**, as `find_repr` costs OCaml (ctype.ml:720-724). It is
--
compiler-rust/docs/CHECKER_REWRITE.md-4859-Open after the fourth turn, each with the recommended answer.
compiler-rust/docs/CHECKER_REWRITE.md-4860-
compiler-rust/docs/CHECKER_REWRITE.md-4861-1. *An instance of a template captured from an opened row.* A template
compiler-rust/docs/CHECKER_REWRITE.md:4862:   made from a segment has unopened rows. A template R5a captures from a
compiler-rust/docs/CHECKER_REWRITE.md-4863-   binder's type may hold an opened generic row: its instance would copy
compiler-rust/docs/CHECKER_REWRITE.md-4864-   the chains as stored, so two fields that share a chain in the scheme
compiler-rust/docs/CHECKER_REWRITE.md-4865-   would share one in the instance (OCaml gives each a `ref None`), and
compiler-rust/docs/CHECKER_REWRITE.md-4866-   a copied reference would name the scheme's holder rows. Recommended:
compiler-rust/docs/CHECKER_REWRITE.md:4867:   R5a keeps one bit per template ("has an opened row", as `OPEN_ROW`
compiler-rust/docs/CHECKER_REWRITE.md-4868-   for cells) and runs the fourth case of `copy_refs` over such an
compiler-rust/docs/CHECKER_REWRITE.md-4869-   instance; no kernel change.
compiler-rust/docs/CHECKER_REWRITE.md-4870-2. *The order of `unify env rm more` for a fixed row whose `more` is not
--
compiler-rust/docs/CHECKER_REWRITE.md-4892-
compiler-rust/docs/CHECKER_REWRITE.md-4893-35. **The cut of variant rows into R3f and R3n stands**, and R3h, R3i and
compiler-rust/docs/CHECKER_REWRITE.md-4894-    R3j depend on R3n: a generated case of any of them copies a row.
compiler-rust/docs/CHECKER_REWRITE.md:4895:36. **An instance of a template captured from an opened row is R5a's.**
compiler-rust/docs/CHECKER_REWRITE.md-4896-    One bit per template ("has an opened row", as `OPEN_ROW` is for
compiler-rust/docs/CHECKER_REWRITE.md-4897-    cells) and the fourth case of `copy_refs` over such an instance.
compiler-rust/docs/CHECKER_REWRITE.md-4898-    Nothing in R3 meets it: a template made from a segment has unopened
--
compiler-rust/docs/CHECKER_REWRITE.md-5233-      `compare` (the order of two names, `Longident.cmp`), `complete`
compiler-rust/docs/CHECKER_REWRITE.md-5234-      (the answer of one module type for one name, as `Completion`: a
compiler-rust/docs/CHECKER_REWRITE.md-5235-      type, abstract, missing, other) and `compatible` (the last test
compiler-rust/docs/CHECKER_REWRITE.md:5236:      for two different paths). R5a supplies it over its module types
compiler-rust/docs/CHECKER_REWRITE.md-5237-      and installs it before the first unification of a unit; with none
compiler-rust/docs/CHECKER_REWRITE.md-5238-      installed any two packages are a clash: without `compare` the
compiler-rust/docs/CHECKER_REWRITE.md-5239-      kernel cannot put two name lists in one order.
--
compiler-rust/docs/CHECKER_REWRITE.md-5246-      is an abbreviation that sits above its memorized expansion, which
compiler-rust/docs/CHECKER_REWRITE.md-5247-      `expand_head` does not produce (the expansion is made at the
compiler-rust/docs/CHECKER_REWRITE.md-5248-      abbreviation's level, and a lowering of one reaches the other).
compiler-rust/docs/CHECKER_REWRITE.md:5249:      Stated as an assumption; R5a's tests on real module types are
compiler-rust/docs/CHECKER_REWRITE.md-5250-      where a difference would show.
compiler-rust/docs/CHECKER_REWRITE.md-5251-    - *No differential judge.* The differential program has no module
compiler-rust/docs/CHECKER_REWRITE.md-5252-      types and the old checker's `unify_package` is not reached by it.
compiler-rust/docs/CHECKER_REWRITE.md-5253-      R3p is accepted on three hand-built tests with a supplier written
compiler-rust/docs/CHECKER_REWRITE.md:5254:      in the test file, each quoting the OCaml lines it follows. R5a
compiler-rust/docs/CHECKER_REWRITE.md-5255-      owns the comparison with the old checker on real packages.
compiler-rust/docs/CHECKER_REWRITE.md-5256-    - `allow_absent` (subtyping) is R3j's: `Completion::Abstract` and
compiler-rust/docs/CHECKER_REWRITE.md-5257-      `Completion::Missing` are separate answers so that R3j can skip
--
compiler-rust/docs/CHECKER_REWRITE.md-6548-     constructors (`with Not_found`, 3703-3704) and `enlarge_visit`
compiler-rust/docs/CHECKER_REWRITE.md-6549-     into the node itself (3500). Built in this turn, with
compiler-rust/docs/CHECKER_REWRITE.md-6550-     `the_table_keeps_both_upper_bits_of_a_variance` on a compiled
compiler-rust/docs/CHECKER_REWRITE.md:6551:     unit. Until R5a fills the rows of other units' types, a coercion
compiler-rust/docs/CHECKER_REWRITE.md-6552-     through such a type is as strict as unification.
compiler-rust/docs/CHECKER_REWRITE.md-6553-
compiler-rust/docs/CHECKER_REWRITE.md-6554-122. **Quiet regions; the tags of a row are classified before a pair
--
compiler-rust/docs/CHECKER_REWRITE.md-7005-left descriptor, pushes a `PackageEnd` frame and then one pair a name,
compiler-rust/docs/CHECKER_REWRITE.md-7006-reverses the pairs' part of `frames` so that they pop in name order, and
compiler-rust/docs/CHECKER_REWRITE.md-7007-on a clash cuts `frames` and `saved` back. `package_end`: equal paths are
compiler-rust/docs/CHECKER_REWRITE.md:7008:done; otherwise `PackageDecls::compatible` decides. What R5a must supply
compiler-rust/docs/CHECKER_REWRITE.md-7009-is the trait's three functions (decision 52) and the installation of the
compiler-rust/docs/CHECKER_REWRITE.md-7010-supplier in `Checker::packages`.
compiler-rust/docs/CHECKER_REWRITE.md-7011-
--
compiler-rust/docs/CHECKER_REWRITE.md-7044-   generic level; `Tpoly (t, [])` against another type a clash), then add
compiler-rust/docs/CHECKER_REWRITE.md-7045-   `EXPLAIN` to `univar_plan_agrees_on_generated_cases`.
compiler-rust/docs/CHECKER_REWRITE.md-7046-4. *The levels of a package's completions* are the lower of the two
compiler-rust/docs/CHECKER_REWRITE.md:7047:   nodes' levels (decision 52). Recommended: accept; R5a's tests judge.
compiler-rust/docs/CHECKER_REWRITE.md-7048-5. *Nested scopes are quadratic*, as in OCaml. Recommended: accept: a
compiler-rust/docs/CHECKER_REWRITE.md-7049-   binder nested in a binder is a method inside a polymorphic field, and
compiler-rust/docs/CHECKER_REWRITE.md-7050-   the depth is the nesting of the source.
--
compiler-rust/docs/CHECKER_REWRITE.md-7221-`find_newtype_level`, ctype.ml:2085-2091, read the same thing). Added:
compiler-rust/docs/CHECKER_REWRITE.md-7222-
compiler-rust/docs/CHECKER_REWRITE.md-7223-- `LOCAL` (bit 7 of `TypeInfo::flags`): `in_current_module`. Set by
compiler-rust/docs/CHECKER_REWRITE.md:7224:  the caller that owns the table (`TypeTable::set_local`; R5a), not by
compiler-rust/docs/CHECKER_REWRITE.md-7225-  `from_segment`: a segment does not say whether it is the unit being
compiler-rust/docs/CHECKER_REWRITE.md-7226-  checked. `TypeTable::non_aliasable` and `TypeTable::instantiable` are
compiler-rust/docs/CHECKER_REWRITE.md-7227-  built and read it.
--
compiler-rust/docs/CHECKER_REWRITE.md-7231-  what an abstract type without an annotation is (observed: `k`,
compiler-rust/docs/CHECKER_REWRITE.md-7232-  decision 62). Read only by the last constructor arm, for a type that
compiler-rust/docs/CHECKER_REWRITE.md-7233-  is neither `LOCAL` nor `DATATYPE`. A parameter past the 32nd reads as
compiler-rust/docs/CHECKER_REWRITE.md:7234:  not injective. R5a fills it; the tests of R3h write it by hand.
compiler-rust/docs/CHECKER_REWRITE.md-7235-- `expands_to_datatype` of `t1'`, `t1` and `t2` (ctype.ml:2356) is the
compiler-rust/docs/CHECKER_REWRITE.md-7236-  `DATATYPE` flag of the row of the two heads' type: the heads are of
compiler-rust/docs/CHECKER_REWRITE.md-7237-  one type, and `t1` and `t2` expand to them, so the three chains end
--
compiler-rust/docs/CHECKER_REWRITE.md-7537-**No supplier.** `Checker::locals` is `None` and two different data
compiler-rust/docs/CHECKER_REWRITE.md-7538-types meet: a clash, as decision 52 answers for packages: the kernel
compiler-rust/docs/CHECKER_REWRITE.md-7539-has no declaration to compare and must not accept a pattern on a
compiler-rust/docs/CHECKER_REWRITE.md:7540:guess. R5a installs a supplier before it types a pattern, so the
compiler-rust/docs/CHECKER_REWRITE.md-7541-answer is reached only by a test.
compiler-rust/docs/CHECKER_REWRITE.md-7542-
compiler-rust/docs/CHECKER_REWRITE.md-7543-**71. What a unit that never types a pattern pays.** *What changed in
--
compiler-rust/docs/CHECKER_REWRITE.md-9835-
compiler-rust/docs/CHECKER_REWRITE.md-9836-R4 deliberately leaves: reads through a type that no lookup of this unit
compiler-rust/docs/CHECKER_REWRITE.md-9837-named (the inferred type of `Dep.f()` mentions `Other.t`), reads of an
compiler-rust/docs/CHECKER_REWRITE.md:9838:expansion that crosses a unit (R5a fills `expand::TypeTable` rows and logs
compiler-rust/docs/CHECKER_REWRITE.md-9839-there), the CRC closure of a loaded unit and the `.cmi` import list (R5c),
compiler-rust/docs/CHECKER_REWRITE.md-9840-and the port of the item-read consumer (R9c). Until R9c the old
compiler-rust/docs/CHECKER_REWRITE.md-9841-`unit_reads` walk runs on the bridge's typed tree.
--
compiler-rust/src/tc/expand.rs-56-/// compiler/ml/ctype.ml:1870-1872: `Pident`). With no [`NEWTYPE`] such a
compiler-rust/src/tc/expand.rs-57-/// type is `non_aliasable`: no equation refines it and it is compatible
compiler-rust/src/tc/expand.rs-58-/// with no other type ([`TypeTable::non_aliasable`]). Set by the caller
compiler-rust/src/tc/expand.rs:59:/// that owns the table, with [`TypeTable::set_local`] (R5a; the tests of
compiler-rust/src/tc/expand.rs-60-/// R3h): [`TypeTable::from_segment`] does not set it, since a segment
compiler-rust/src/tc/expand.rs-61-/// does not say whether it is the unit being checked or one it imports,
compiler-rust/src/tc/expand.rs-62-/// whose types are paths through a module. Read by R3h.
--
compiler-rust/src/tc/expand.rs-65-/// compiler/ml/ctype.ml:1374: a bare identifier that `Predef` binds).
compiler-rust/src/tc/expand.rs-66-/// With no manifest such a type is contractive
compiler-rust/src/tc/expand.rs-67-/// ([`TypeTable::contractive`]). Set by the caller that owns the table,
compiler-rust/src/tc/expand.rs:68:/// with [`TypeTable::set_predefined`] (R5a; the tests of R3h):
compiler-rust/src/tc/expand.rs-69-/// [`TypeTable::from_segment`] does not set it. Read by R3h.
compiler-rust/src/tc/expand.rs-70-pub const PREDEF: u8 = 1;
compiler-rust/src/tc/expand.rs-71-/// Head flag of a constructor node whose slot 0 holds a private expansion
--
compiler-rust/src/tc/expand.rs-140-    /// Per row of `rows`: bit `i` is set when parameter `i` is injective
compiler-rust/src/tc/expand.rs-141-    /// (`Variance.(mem Inj)`). Empty, or shorter than `rows`, for types
compiler-rust/src/tc/expand.rs-142-    /// without an injective parameter ([`TypeTable::injective`]). Filled
compiler-rust/src/tc/expand.rs:143:    /// by the caller that owns the table (R5a). (R3h)
compiler-rust/src/tc/expand.rs-144-    pub injective_bits: Vec<u32>,
compiler-rust/src/tc/expand.rs-145-    /// Per row of `rows`: bit `i` is set when parameter `i` of the
compiler-rust/src/tc/expand.rs-146-    /// declaration is not a variable (a constrained parameter: `not
compiler-rust/src/tc/expand.rs-147-    /// (is_Tvar (repr tv))` over `type_params`, compiler/ml/ctype.ml:
compiler-rust/src/tc/expand.rs-148-    /// 1517-1523). Empty, or shorter than `rows`, for types whose
compiler-rust/src/tc/expand.rs-149-    /// parameters are all variables ([`TypeTable::constrained`]). Filled
compiler-rust/src/tc/expand.rs:150:    /// by the caller that owns the table (R5a). (R3h)
compiler-rust/src/tc/expand.rs-151-    pub constrained_bits: Vec<u32>,
compiler-rust/src/tc/expand.rs-152-}
compiler-rust/src/tc/expand.rs-153-
--
compiler-rust/src/tc/expand.rs-328-    /// (`Variance.(mem May_pos v || mem May_neg v)`, compiler/ml/ctype.ml:
compiler-rust/src/tc/expand.rs-329-    /// 1591-1599, 1639-1647): true for a type whose declaration the table
compiler-rust/src/tc/expand.rs-330-    /// does not have (`with Not_found -> List.iter (occur_rec bound) tl`),
compiler-rust/src/tc/expand.rs:331:    /// which is every type of another unit until R5a fills its rows. Two
compiler-rust/src/tc/expand.rs-332-    /// bounds tests and two loads. (R3g)
compiler-rust/src/tc/expand.rs-333-    #[inline]
compiler-rust/src/tc/expand.rs-334-    pub fn may_occur(&self, type_index: u32, parameter: u32) -> bool {
--
compiler-rust/src/tc/expand.rs-343-    /// positively and whether it may occur negatively; `None` for a type
compiler-rust/src/tc/expand.rs-344-    /// whose declaration the table does not have (`Env.find_type`'s
compiler-rust/src/tc/expand.rs-345-    /// `Not_found`, compiler/ml/ctype.ml:3703-3704, 3500), which is every
compiler-rust/src/tc/expand.rs:346:    /// type of another unit until R5a fills its rows. O(1): two bounds
compiler-rust/src/tc/expand.rs-347-    /// tests and two loads. (R3j)
compiler-rust/src/tc/expand.rs-348-    #[inline]
compiler-rust/src/tc/expand.rs-349-    pub fn upper(&self, type_index: u32, parameter: u32) -> Option<(bool, bool)> {
--
compiler-rust/src/tc/rows.rs-288-}
compiler-rust/src/tc/rows.rs-289-
compiler-rust/src/tc/rows.rs-290-/// What [`Checker::unify_package`] asks of the declarations, which the
compiler-rust/src/tc/rows.rs:291:/// kernel does not have (CHECKER_REWRITE 8.6, decision 52). R5a supplies
compiler-rust/src/tc/rows.rs-292-/// it over its module types; the tests of R3p supply one built by hand.
compiler-rust/src/tc/rows.rs-293-/// Three questions and no state the kernel reads: the names of a package
compiler-rust/src/tc/rows.rs-294-/// are ordered by `Longident.cmp`, which is on the declarations' side.
--
compiler-rust/src/tc/rows.rs-351-}
compiler-rust/src/tc/rows.rs-352-
compiler-rust/src/tc/rows.rs-353-/// What pattern mode asks of the declarations, which the kernel does not
compiler-rust/src/tc/rows.rs:354:/// have (CHECKER_REWRITE 8.9). R5a supplies it; the tests of R3h supply
compiler-rust/src/tc/rows.rs-355-/// one built by hand. Held in [`Checker::locals`]; without one, `reify`
compiler-rust/src/tc/rows.rs-356-/// of a type that has a variable stops the compiler (a caller that types
compiler-rust/src/tc/rows.rs-357-/// a pattern installs one first) and two different data types clash.
--
compiler-rust/src/tc/unify.rs-347-    /// 8.6, decision 127)
compiler-rust/src/tc/unify.rs-348-    pub scope_floor: u32,
compiler-rust/src/tc/unify.rs-349-    /// What [`Checker::unify_package`] asks about module types; `None`
compiler-rust/src/tc/unify.rs:350:    /// until a caller that has declarations sets it (R5a). (R3p)
compiler-rust/src/tc/unify.rs-351-    pub packages: Option<Box<dyn super::rows::PackageDecls>>,
compiler-rust/src/tc/unify.rs-352-    /// `current_newtype_level` (compiler/ml/ctype.ml:1802-1808): the level
compiler-rust/src/tc/unify.rs-353-    /// of the pattern being typed, or 0 outside
--
compiler-rust/src/tc/unify.rs-359-    /// a caller keeps to cut back to ([`Checker::cut_equations`]). (R3h)
compiler-rust/src/tc/unify.rs-360-    pub equations: Vec<super::rows::Equation>,
compiler-rust/src/tc/unify.rs-361-    /// What `reify` and `mcomp` ask about declarations; `None` until a
compiler-rust/src/tc/unify.rs:362:    /// caller that has declarations sets it (R5a). (R3h)
compiler-rust/src/tc/unify.rs-363-    pub locals: Option<Box<dyn super::rows::LocalDecls>>,
compiler-rust/src/tc/unify.rs-364-    /// The open attempts of pattern mode, innermost last; empty outside
compiler-rust/src/tc/unify.rs-365-    /// a pattern unification. (R3r)
```

## 8. Corpus census (regex estimates)

**28 measurements / 28 rows**. For each D = tests/tests/src or packages/@rescript/runtime, first row: `git ls-tree --name-only HEAD:$D | grep -Ec '\.resi?$'`. Each pattern P: `git grep -nE "$P" HEAD -- ":(glob)$D/*.res" ":(glob)$D/*.resi" | wc -l`. Last row: same pathspecs, `git grep -LE "$P" HEAD | wc -l` (paths after HEAD). Counts matching **lines**, not parsed declarations. Anchors miss same-line attributes, semicolons, split headers and tabs. Record/variant headers miss bodies starting on later lines; abstract overcounts wrapped equations. Capitalized patterns also match expressions/modules. Attributes, spreads, optional fields, package/object/row tokens include nondeclaration contexts and comments/strings; repeating a feature on a line counts once. Negative file search misses bare expressions and includes comment-only files, excludes nested lets/modules; actual declaration-only count not checked.

|Feature|P|Tests|Runtime|
|---|---|---:|---:|
|files|ls-tree (below)|803|158|
|type|`^ *type +`|1199|674|
|type rec|`^ *type +rec +`|146|8|
|and members|`^ *and +[a-z]`|35|16|
|abstract|`^ *(type\|and) +[^=;{]+$`|180|246|
|record|`^ *(type\|and) +.*= *(private +)?\{`|350|94|
|variant|`^ *(type\|and) +.*= *(\\| *\|[A-Z][[:alnum:]_]*(\(\| *\\|\|$))`|248|25|
|GADT|`(\\|\|=) *[A-Z][A-Za-z0-9_]*(\([^)]*\))? *:`|125|0|
|inline record|`[A-Z][A-Za-z0-9_]*\( *\{`|490|123|
|record spread|`(\{\|,) *\.\.\.\|^ *\.\.\.`|358|80|
|variant spread|`\\| *\.\.\.`|15|0|
|private|`(^\|[^[:alnum:]_])private([^[:alnum:]_]\|$)`|76|17|
|open type|`= *\.\.([^.]\|$)`|32|0|
|extension|`^ *(type\|and) .*\+=`|35|0|
|constraint|`(^\|[^[:alnum:]_])constraint([^[:alnum:]_]\|$)`|9|0|
|variance|`[<,] *[+-] *'`|4|36|
|unboxed|`@unboxed([^[:alnum:]_]\|$)`|216|32|
|tag|`@tag([^[:alnum:]_]\|$)`|16|12|
|untagged|`@untagged([^[:alnum:]_]\|$)`|0|0|
|as|`@as([^[:alnum:]_]\|$)`|325|125|
|optional field|`\?:`|117|1347|
|object|`\{ *("\|\.\.([^.]\|$))`|337|135|
|poly variant|`\[ *(#\|>\|<)`|155|110|
|explicit poly|`'[a-zA-Z0-9_]+\.`|95|1|
|package|`(^\|[^[:alnum:]_])module *\(`|278|4|
|external|`^ *external +`|250|1319|
|exception|`^ *exception +`|107|9|
|declaration-only candidate files|`^ *(let\|module\|include\|import\|export\|switch\|if\|assert\|for\|while\|try\|await)([^[:alnum:]_]\|$)`|40|26|

## 9. Declaration-error snapshots

**53 constructors / 53 rows**. Source search: `git show HEAD:compiler/ml/typedecl.ml | sed -n '25,55p' | grep -c '^  |'` and corresponding typetexp.ml:28–52. Row references point to report_error branches (D/T as above). Regex searched over each expected file after stripping ANSI SGR and collapsing whitespace; counts are snapshot files, not error occurrences. Fixture paths relative to tests/build_tests/super_errors, matching expected basename without .expected. Zero means no message-pattern hit, not proof of unreachability. Multiple report arms grouped per error; runtime execution and semantic disambiguation of incidental matches not checked.

|Reporter line · error|Message text search|Count|Up to three fixtures|
|---|---|---:|---|
|D2206 Repeated_parameter|`A type parameter occurs several times`|1|fixtures/repeated_type_parameter.res|
|D2207 Duplicate_constructor|`Two constructors are named`|1|fixtures/duplicate_variant_constructor.res|
|D2208 Duplicate_label|`is defined several times in (this\|the) record`|2|fixtures/duplicate_labels_error.res, fixtures/record_type_spreads.res|
|D2213 Object_spread_with_record_field|`You cannot mix a record field with an object type spread`|3|fixtures/mix_object_record_spread.res, fixtures/mix_object_record_spread_constructor.res, fixtures/object_spread_with_record_field.res|
|D2224 Recursive_abbrev|`The type abbreviation .*? is cyclic`|1|fixtures/recursive_type_abbrev_cycle.res|
|D2225 Cycle_in_def|`The definition of .*? contains a cycle`|0|—|
|D2229 Definition_mismatch|`This variant or record definition does not match`|1|fixtures/definition_mismatch.res|
|D2236 Constraint_failed|`Constraints are not satisfied in this type`|1|fixtures/warning_62_constraint_on_gadt.res|
|D2242 Parameters_differ|`In the definition of .*?, type .*? should be`|1|fixtures/recursive_type_parameters_differ.res|
|D2247 Inconsistent_constraint|`The type constraints are not consistent`|1|fixtures/inconsistent_constraint.res|
|D2252 Type_clash|`This type constructor expands to type`|0|—|
|D2257 Null_arity_external|`External identifiers must be functions`|1|fixtures/external_null_arity.res|
|D2258 Unbound_type_var|`A type variable is unbound in this type declaration`|0|—|
|D2278 Unbound_type_var_ext|`A type variable is unbound in this extension constructor`|0|—|
|D2282 Cannot_extend_private_type|`Cannot extend private type definition`|1|fixtures/cannot_extend_private_type.res|
|D2285 Not_extensible_type|`is not extensible`|1|fixtures/not_extensible_type.res|
|D2288 Extension_mismatch|`This extension does not match the definition of type`|1|fixtures/extension_arity_mismatch.res|
|D2293 Rebind_wrong_type|`The constructor .*? has type .*? but was expected to be of type`|2|fixtures/extension_rebind_mismatch.res, fixtures/local_exception_rebind_not_exception.res|
|D2299 Rebind_mismatch|`whose declaration does not match the declaration of type`|0|—|
|D2304 Rebind_private|`The constructor [\w.]+ is private`|1|fixtures/extension_rebind_private.res|
|D2307 Bad_variance|`In this definition, (a type variable\|expected parameter)`|3|fixtures/bad_variance.res, fixtures/bad_variance_contra.res, fixtures/object_settable_field_covariant_param.res|
|D2343 Unavailable_type_constructor|`The definition of type .*? is unavailable`|0|—|
|D2345 Bad_fixed_type|`This fixed type`|1|fixtures/fixed_type_no_row_variable.res|
|D2346 Varying_anonymous|`In this GADT definition`|1|fixtures/gadt_varying_anonymous.res|
|D2349 Bad_immediate_attribute|`Types marked with the immediate attribute`|1|fixtures/bad_immediate_attribute.res|
|D2352 Bad_unboxed_attribute|`This type cannot be unboxed because`|4|fixtures/bad_unboxed_attribute_abstract.res, fixtures/bad_unboxed_attribute_extensible.res, fixtures/bad_unboxed_attribute_many_fields.res|
|D2354 Nonrec_gadt|`GADTs require recursive type syntax`|4|fixtures/gadt_nonrec_later_constructor.res, fixtures/gadt_nonrec_signature.res, fixtures/gadt_rec_missing.res|
|D2358 Variant_runtime_representation_mismatch|`Both variants unboxed configuration must match\|The @tag attribute does not match for this variant`|3|fixtures/variant_spread_tag_missing.res, fixtures/variant_spread_tag_value_mismatch.res, fixtures/variant_spread_unboxed_mismatch.res|
|D2385 Variant_spread_fail|`not a valid type to spread\|only possible to spread variants\|Type parameters are not supported in variant type spreads\|variants with overlapping constructors`|8|fixtures/variant_spread_abstract_type.res, fixtures/variant_spread_bool.res, fixtures/variant_spread_duplicate_constructors.res|
|T808 Unbound_type_variable|`Unbound type parameter`|3|fixtures/local_exception_rebind_decl_unbound_type_var.res, fixtures/unbound_type_var.res, fixtures/unbound_type_var_extension.res|
|T813 Unbound_type_constructor|`This type constructor, .*? can't be found`|3|fixtures/alias_path_hint_type.res, fixtures/type_abbrev_missing_rec.res, fixtures/typetexp_unbound_type_constructor.res|
|T822 Unbound_type_constructor_2|`is not yet completely defined`|2|fixtures/incomplete_type_constructor_object.res, fixtures/incomplete_type_constructor_polyvariant.res|
|T824 Type_arity_mismatch|`is not generic so expects no arguments\|expects \d+ type arguments?, but is given`|3|fixtures/record_rest_type_arity_mismatch.res, fixtures/type_arity_mismatch.res, fixtures/type_arity_mismatch_non_generic.res|
|T838 Type_mismatch|`should be an instance of type`|2|fixtures/constraint_failed.res, fixtures/typetexp_type_mismatch.res|
|T843 Alias_type_mismatch|`This alias is bound to type`|1|fixtures/typetexp_alias_type_mismatch.res|
|T848 Present_has_conjunction|`The present constructor .*? has a conjunctive type`|1|fixtures/polyvariant_present_has_conjunction.res|
|T850 Present_has_no_type|`The present constructor .*? has no type`|1|fixtures/polyvariant_present_has_no_type.res|
|T852 Constructor_mismatch|`This variant type contains a constructor`|1|fixtures/polyvariant_constructor_mismatch.res|
|T858 Not_a_variant|`does not expand to a polymorphic variant type`|1|fixtures/typetexp_not_a_variant.res|
|T867 Invalid_variable_name|`type variable names cannot start with an underscore`|1|fixtures/invalid_type_variable_name.res|
|T872 Cannot_quantify|`The universal type variable .*? cannot be generalized`|1|fixtures/cannot_quantify.res|
|T879 Multiple_constraints_on_type|`Multiple constraints for type`|1|fixtures/multiple_constraints_on_type.res|
|T881 Method_mismatch|`Method '.*?' has type`|1|fixtures/object_method_mismatch.res|
|T886 Unbound_value|`The value [\w.]+ can't be found`|12|fixtures/alias_path_hint_value.res, fixtures/default_refers_to_later_param.res, fixtures/jinterp.res|
|T939 Unbound_constructor|`The variant constructor [\w.]+ can't be found`|11|fixtures/alias_chain_constructor_direct_missing.res, fixtures/alias_chain_constructor_misspelled.res, fixtures/alias_path_hint_alias_outside.res|
|T954 Unbound_label|`trying to access the record field\|refers to a record field, but no corresponding record type is in scope`|7|fixtures/access_record_field_on_array.res, fixtures/access_record_field_on_option.res, fixtures/alias_chain_constructor_label_missing.res|
|T918 Unbound_module|`The module or file [\w.]+ can't be found`|3|fixtures/alias_path_hint_module.res, fixtures/file_config_open_missing.res, fixtures/modules1.res|
|T998 Unbound_modtype|`Unbound module type`|4|fixtures/alias_path_hint_modtype_alias.res, fixtures/alias_path_hint_modtype_qualified.res, fixtures/alias_path_hint_modtype_unqualified.res|
|T1001 Illegal_reference_to_recursive_module|`Illegal recursive module reference`|1|fixtures/illegal_recursive_module_reference.res|
|T1003 Access_functor_as_structure|`is a functor, not a structure`|1|fixtures/access_functor_as_structure.res|
|T1005 Cannot_scrape_alias|`is an alias for module .*?, which is missing`|0|—|
|T1008 Opened_object|`Illegal open object type`|1|fixtures/object_inherit_opened.res|
|T1014 Not_an_object|`The type .*? is not an object type`|2|fixtures/mix_record_object_spread.res, fixtures/object_inherit_not_an_object.res|
