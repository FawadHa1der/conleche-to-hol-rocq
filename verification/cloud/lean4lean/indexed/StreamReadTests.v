(** Probe the boundaries of the syntactic recognizer. These are
    tests on raw records, without assuming every example is admitted. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData ComposeTable
  StreamRead StreamReadTable StreamReadRequest.
Import ListNotations.

Definition a:=arr (leaf 17) (leaf 23).
Definition zero:=node a 0 [].
Definition one:=node a 1 [0;0].
Definition extra:=node a 8 [7].
Definition shadow:=node a 1 [0].
Definition normal_table:graph:=[[0;0];[]].

Example interleaved :
  scan [one;extra;zero] 2=Some (D (leaf 0),normal_table) /\
  inspect [one;extra;zero]=None.
Proof. now split. Qed.

Example shadowing :
  scan [shadow;one;zero] 2=Some (D (leaf 0),[[0];[]]) /\
  scan [one;shadow;zero] 2=Some (D (leaf 0),normal_table) /\
  inspect [shadow;one;zero]=None.
Proof. repeat split. Qed.

Example backwards :
  scan [node a 1 [1];zero] 2=None /\
  scan [one;node a 0 [1]] 2=None /\
  scan [one] 2=None /\
  scan [node (leaf 0) 1 [0];zero] 2=None.
Proof. repeat split. Qed.

Definition implicit_value:=ELam NameAnon BImplicit (paint a) (EBVar 0).
Definition hidden:=entry opaque (index 0) [] (paint (D a)) (value a []).
Definition renamed:=entry exposed (index 0) [] (paint (D a)) implicit_value.

Example metadata :
  expr_eqb implicit_value (value a [])=true /\
  accept a [renamed] 1=None /\
  accept a [hidden] 1=None /\
  accept a [hidden;zero] 1=None /\
  accept a [zero;hidden] 1=Some [[]].
Proof. repeat split. Qed.

Example submissions :
  inspect_inputs [request a 0 [];request a 1 [0;0]]=Some (D (leaf 0),normal_table) /\
  inspect_inputs [request a 1 [0;0];request a 0 []]=None /\
  inspect_inputs [request a 0 [];request a 0 []]=None /\
  inspect_inputs [InputDefinition HintOpaque (index 0) [] (paint (D a)) (value a []) InputUnsafe]=None.
Proof. repeat split. Qed.

Example paid :
  run 1 (inputs a normal_table)=None /\
  run 2 (inputs a normal_table)=Some (table a normal_table).
Proof. now split. Qed.

Print Assumptions interleaved.
Print Assumptions shadowing.
Print Assumptions backwards.
Print Assumptions metadata.
Print Assumptions submissions.
Print Assumptions paid.
