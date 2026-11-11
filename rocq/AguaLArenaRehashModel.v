(** Finite outer scan of a deferred mark range, carrying the exact remaining
    displacement budget and propagating either actual reinsertion abort. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaProbe AguaLArenaGrowUpModel AguaLArenaReinsertInnerModel.
Import X64Words AguaL AguaLArenaProbe AguaLArenaGrowUpModel AguaLArenaReinsertInnerModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaRehashModel.
Definition rehashSlot kind a n ob bt i e m := innerChain kind a n ob bt i e (upRead m a ob i) m.
Fixpoint rehashFuel fuel kind a n ob bt h upper e m := match fuel with
| O=>Some (m,e)
| Datatypes.S k=>if U h<?U upper then
    match rehashSlot kind a n ob bt h e m with None=>None | Some (next,budget)=>
      rehashFuel k kind a n ob bt (add h (W 1)) upper budget next end
    else Some (m,e) end.
Definition rehash kind a n ob bt h upper e m := rehashFuel (Z.to_nat (U upper-U h)) kind a n ob bt h upper e m.
Local Opaque U W add mul.
Theorem rehash_equation kind a n ob bt h upper e m : rehash kind a n ob bt h upper e m=
  if U h<?U upper then
    match rehashSlot kind a n ob bt h e m with None=>None | Some (next,budget)=>
      rehash kind a n ob bt (add h (W 1)) upper budget next end else Some (m,e).
Proof.
  unfold rehash; destruct (U h<?U upper) eqn:More.
  - rewrite probe_budget_next by (apply Z.ltb_lt; exact More); cbn [rehashFuel]; rewrite More; reflexivity.
  - apply Z.ltb_ge in More; replace (Z.to_nat (U upper-U h)) with 0%nat by lia; reflexivity.
Qed.
Print Assumptions rehash_equation.
End AguaLArenaRehashModel.
