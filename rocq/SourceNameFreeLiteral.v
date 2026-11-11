(** Fabricated literal constructor heads are controlled by the actual
    installed literal-capability guards, not by the literal input syntax. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax MemberNameSyntax BlockParts BlockInstall CoreLiteralGuards CoreLiterals CoreReduction SourceNameFreeSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNameFreeLiteral.
Import BlockInstallation CoreLiterals SourceNameFreeSyntax.
Definition NatNames env names:=natLitSupported env=true->
  Forall(fun n=>Name_mem n names=false)[natName;natZeroName;natSuccName].
Definition StringNames env names:=strLitSupported env=true->
  Forall(fun n=>Name_mem n names=false)[stringName;stringOfListName;listNilName;listConsName;charName;charOfNatName].
Lemma nat_head:forall env names,NatNames env names->natLitSupported env=true->Name_mem natName names=false.
Proof. intros env names free guard;exact(proj1(Forall_forall _ _)(free guard)natName(or_introl eq_refl)). Qed.
Lemma string_head:forall env names,StringNames env names->strLitSupported env=true->Name_mem stringName names=false.
Proof. intros env names free guard;exact(proj1(Forall_forall _ _)(free guard)stringName(or_introl eq_refl)). Qed.
Lemma nat_constructor:forall env names,NatNames env names->natLitSupported env=true->forall n,R names(natLitToConstructor n).
Proof.
  intros env names free guard n;pose proof(proj1(Forall_forall _ _)(free guard))as heads.
  destruct n;[apply heads;simpl;tauto|apply app;split;[apply heads;simpl;tauto|reflexivity]].
Qed.
Lemma string_constructor:forall env names,StringNames env names->strLitSupported env=true->forall s,R names(strLitToConstructor s).
Proof.
  intros env names free guard s;pose proof(proj1(Forall_forall _ _)(free guard))as heads.
  unfold strLitToConstructor;apply app;split;[apply heads;simpl;tauto|].
  induction s;unfold R in *;cbn[charListToConstructor MemberNameSyntax.occDeep];repeat rewrite orb_false_iff;repeat split;
    try exact IHs;try reflexivity;apply heads;simpl;tauto.
Qed.
Section Calls.
Variables(env:Env)(names:list Name)(r:CoreReduction.Calls).
Hypothesis calls:Calls env names r.
Hypothesis nat_names:NatNames env names.
Hypothesis string_names:StringNames env names.
Theorem major:forall d e v,R names e->litMajorToCtor(CoreReduction.checkerOps r)env d e=ret v->R names v.
Proof.
  intros d e v he hr;destruct e;cbn[litMajorToCtor litToCtorIfNat]in hr;try solve[inversion hr;subst;exact he].
  destruct l;cbn[litMajorToCtor litToCtorIfNat]in hr.
  - destruct(natLitSupported env)eqn:guard;inversion hr;subst;[exact(nat_constructor env names nat_names guard _)|exact he].
  - destruct(strLitSupported env)eqn:guard;[eapply normal;[exact calls|exact(string_constructor env names string_names guard l)|exact hr]|inversion hr;subst;exact he].
Qed.
Theorem projection:forall d e v,R names e->projLitToCtor(CoreReduction.checkerOps r)env d e=ret v->R names v.
Proof.
  intros d e v he hr;destruct e;cbn[projLitToCtor]in hr;try solve[inversion hr;subst;exact he].
  destruct l;cbn[projLitToCtor]in hr;[inversion hr;subst;exact he|].
  destruct(strLitSupported env)eqn:guard;[eapply normal;[exact calls|exact(string_constructor env names string_names guard l)|exact hr]|inversion hr;subst;exact he].
Qed.
End Calls.
End SourceNameFreeLiteral.
Print Assumptions SourceNameFreeLiteral.major.
