- A module that is compiled again under `rescript watch` no longer finds its own
  earlier version under its name: `Own.t` inside `Own.res` is an error, as in a
  clean build.
