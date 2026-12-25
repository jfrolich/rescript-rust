- The check-mode lowering takes the external-shadow decision in the walk
  of the naming replay, by counts of the covering bindings per name, and
  stops descending statements once the unit's last function literal is
  found; the pass over binder nodes and sites is removed.
