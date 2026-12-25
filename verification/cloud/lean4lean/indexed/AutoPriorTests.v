(** Controls on first-visible lookup, shortest orders and the gap
    between forwarding recognition and successful public admission. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData PickTable.
From Joint Require AppendPickBatch AutoPrior AutoPriorEnd.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition p := index 41.
Definition q := index 3.
Definition r := index 70.
Definition z := index 19.
Definition a := leaf 0.
Definition old := table [p;q;r] a [[1];[0];[]].
Definition fresh := request [p;q;r;z] a 3 [1].
Definition extended := node [p;q;r;z] a 3 [1]::old.

(** The old table is accepted by actual checking from empty. The
    referenced name q needs p behind it. Newer r is irrelevant. *)
Example chain :
  check_declarations 2 [] (inputs [p;q;r] a [[1];[0];[]])=Accept old /\
  AutoPrior.auto 2 old [fresh]=Some ([p;q],a,extended) /\
  AutoPrior.auto 1 old [fresh]=None.
Proof. vm_compute. repeat split. Qed.

Example skip : AutoPrior.auto 0 old []=Some ([],a,old).
Proof. vm_compute. reflexivity. Qed.

Definition independent := table [p;q] a [[];[]].
Definition nested := request [p;q;z] a 2 [0;1].
Definition result := node [p;q;z] a 2 [0;1]::independent.

Example choices :
  AppendPickBatch.run 2 [p;q] a independent [nested]=Some result /\
  AppendPickBatch.run 2 [q;p] a independent [nested]=Some result /\
  AutoPrior.auto 2 independent [nested]=Some ([q;p],a,result).
Proof. vm_compute. repeat split. Qed.

Definition cycle := node [q] a 0 [0].
Definition ident := node [q] a 0 [].
Definition next := node [q;z] a 1 [0].
Example stale :
  AutoPrior.auto 2 [ident;cycle] [fresh]=Some ([q],a,[next;ident;cycle]) /\
  AutoPrior.auto 2 [cycle;ident] [fresh]=None.
Proof. vm_compute. repeat split. Qed.

Definition stub := entry assumption q [] (paint (D a)) (EBVar 0).
Theorem opaque_header :
  check_declarations 8 [] [submit assumption q [] (paint (D a)) (EBVar 0)]=Accept [stub] /\
  check_declarations 2 [stub] [fresh]=Accept [next;stub] /\
  (~exists ns b,AppendPickBatch.grammar ns b [stub] [fresh]) /\
  forall f,AutoPrior.auto f [stub] [fresh]=None.
Proof.
  split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|].
  apply (@AutoPriorEnd.excluded 2 [stub] [fresh] [next;stub]);vm_compute;reflexivity.
Qed.

Print Assumptions chain.
Print Assumptions skip.
Print Assumptions choices.
Print Assumptions stale.
Print Assumptions opaque_header.
