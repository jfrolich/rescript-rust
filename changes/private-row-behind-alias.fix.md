- Type checker: a module with an open private type (`private [> #a]`, `private {.."k": int}`) can be used through any alias. A valid
  program was refused with "is an alias for module ..., which is missing"; a value of the module could be read at a wrong
  type from another file; `open` of the alias was reported as unused, or a shadowing `open` was not reported.
