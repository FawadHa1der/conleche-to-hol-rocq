(** Actual reverse-array bulk substitution. The fixed array is read from
    its last element while the live prefix decreases. The correspondence
    permits open replacements, including dependencies on earlier slots. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity ListInstantiation
  CachedBulk CachedState.
Import ListNotations.
Unset Implicit Arguments.
Module CachedReverseBulk.
Import BlockInstallation BlockPositivity CachedState.
Fixpoint bounded fuel(vs:list Expr)count e d:=match fuel with
  |0=>e
  |S fuel=>CachedBulk.walk(fun j d=>if j <? length vs then
      let w:=nth(length vs-1-j)vs(EBVar 0)in
      if Nat.eqb j 0 ||Nat.leb(bvarBound w)d then w else bounded fuel vs j w d
    else EBVar(d+j))count e d end.
Lemma reversed_nth:forall A(xs:list A)i default,i<length xs ->
  nth i(rev xs)default=nth(length xs-1-i)xs default.
Proof.
  intros A xs i default hi.
  rewrite rev_nth by exact hi.
  replace(length xs-S i)with(length xs-1-i)by lia;reflexivity.
Qed.
Theorem bounded_forward:forall fuel vs count e d,
  bounded fuel vs count e d=CachedBulk.bounded fuel(rev vs)count e d.
Proof.
  induction fuel as[|fuel ih];intros vs count e d;[reflexivity|].
  cbn[bounded CachedBulk.bounded];rewrite !CachedBulk.walk_reference.
  apply ListInstantiation.ListInstantiation.walk_ext;intros j dep hj.
  rewrite length_rev;destruct(j <? length vs)eqn:hv;[|reflexivity].
  rewrite reversed_nth by(apply Nat.ltb_lt;exact hv).
  destruct(Nat.eqb j 0 || Nat.leb(bvarBound(nth(length vs-1-j)vs(EBVar 0)))dep);
    [reflexivity|apply ih].
Qed.
Definition instantiateRev e vs d:=bounded(length vs)vs(length vs)e d.
Theorem reverse_correct:forall e vs d,instantiateRev e vs d=
  ListInstantiation.ListInstantiation.instantiateList e(rev vs)d.
Proof.
  intros;unfold instantiateRev;rewrite bounded_forward.
  rewrite CachedBulk.bounded_reference by(rewrite ?length_rev;lia).
  replace(length vs)with(length(rev vs))by apply length_rev.
  rewrite firstn_all;reflexivity.
Qed.
Definition instListRevM e vs d:=retC(instantiateRev e vs d).
Theorem reverse_effect:forall e vs d s,instListRevM e vs d s=
  ret(ListInstantiation.ListInstantiation.instantiateList e(rev vs)d,s).
Proof. intros;unfold instListRevM;rewrite reverse_correct;reflexivity. Qed.
End CachedReverseBulk.
Print Assumptions CachedReverseBulk.reverse_correct.
