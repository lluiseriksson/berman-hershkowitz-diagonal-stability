import Lake
open Lake DSL

package berman_hershkowitz where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib BermanHershkowitz where
  roots := #[`BermanHershkowitz]

lean_lib AuditAxioms where
  roots := #[`AuditAxioms]
