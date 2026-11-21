(** The actual qpartition scan preserves its three regions: smaller,
    not smaller, and unexamined, while its pivot remains at hi. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceDependencySortSwap SourceDependencySwapValues.
Unset Implicit Arguments.
Module SourceDependencyScanInvariant.
Module S:=SourceDependencySortSwap.
Module V:=SourceDependencySwapValues.
Definition Region(xs:list nat)lo hi(P:nat->Prop):=forall j,lo<=j->j<hi->P(nth j xs 0).
Definition Invariant xs lo i k hi pivot:=lo<=i /\ i<=k /\ k<=hi /\ hi<length xs /\
 Region xs lo i(fun value=>value<pivot) /\ Region xs i k(fun value=>pivot<=value) /\ nth hi xs 0=pivot.
Theorem smaller xs lo i k hi pivot:Invariant xs lo i k hi pivot->k<hi->nth k xs 0<pivot->
 Invariant(S.swap nat xs i k)lo(S i)(S k)hi pivot.
Proof.
 intros[Lo[IK[KH[Hi[Low[Middle Pivot]]]]]]Step Less.
 split;[lia|split;[lia|split;[lia|split;[rewrite S.size;exact Hi|split]]]].
 - intros j Lower Upper;rewrite V.value by lia.
   destruct(j=?k)eqn:JK;[apply Nat.eqb_eq in JK;subst j;assert(i=k)by lia;subst i;exact Less|].
   destruct(j=?i)eqn:JI;[exact Less|apply Nat.eqb_neq in JI;apply Low;lia].
 - split.
   + intros j Lower Upper;rewrite V.value by lia.
     destruct(j=?k)eqn:JK.
     * apply Nat.eqb_eq in JK;subst j;apply Middle;lia.
     * destruct(j=?i)eqn:JI;[apply Nat.eqb_eq in JI;lia|].
       apply Nat.eqb_neq in JK;apply Middle;lia.
   + rewrite V.value by lia.
     assert(HK:(hi=?k)=false)by(apply Nat.eqb_neq;lia).
     assert(HI:(hi=?i)=false)by(apply Nat.eqb_neq;lia).
     rewrite HK,HI;exact Pivot.
Qed.
Theorem not_smaller xs lo i k hi pivot:Invariant xs lo i k hi pivot->k<hi->pivot<=nth k xs 0->
 Invariant xs lo i(S k)hi pivot.
Proof.
 intros[Lo[IK[KH[Hi[Low[Middle Pivot]]]]]]Step NotLess.
 split;[exact Lo|split;[lia|split;[lia|split;[exact Hi|split;[exact Low|split;[|exact Pivot]]]]]].
 intros j Lower Upper;destruct(Nat.eq_dec j k)as[->|Different];[exact NotLess|apply Middle;lia].
Qed.
Theorem finish xs lo i hi pivot:Invariant xs lo i hi hi pivot->
 Region(S.swap nat xs i hi)lo i(fun value=>value<pivot) /\
 nth i(S.swap nat xs i hi)0=pivot /\ Region(S.swap nat xs i hi)(S i)(S hi)(fun value=>pivot<=value).
Proof.
 intros[Lo[IH[HH[Hi[Low[Middle Pivot]]]]]];split.
 - intros j Lower Upper;rewrite V.value by lia.
   assert(JH:(j=?hi)=false)by(apply Nat.eqb_neq;lia).
   assert(JI:(j=?i)=false)by(apply Nat.eqb_neq;lia).
   rewrite JH,JI;apply Low;assumption.
 - split.
   + rewrite V.value by lia;rewrite Nat.eqb_refl.
     destruct(i=?hi)eqn:Equal;[apply Nat.eqb_eq in Equal;subst i|];exact Pivot.
   + intros j Lower Upper;rewrite V.value by lia.
     destruct(j=?hi)eqn:Equal.
     * apply Nat.eqb_eq in Equal;subst j;apply Middle;lia.
     * assert(JI:(j=?i)=false)by(apply Nat.eqb_neq;lia);rewrite JI.
       apply Nat.eqb_neq in Equal;apply Middle;lia.
Qed.
End SourceDependencyScanInvariant.
Print Assumptions SourceDependencyScanInvariant.finish.
