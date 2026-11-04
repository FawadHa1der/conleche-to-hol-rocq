(** A read-only overlay on a fully installed sequential index answers
    exactly as the corresponding extended environment. No freshness is
    needed: the overlay retains the source's first-match shadowing. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceIndex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceIndexOverlay.
Module I:=SourceIndex.
Lemma find_append:forall xs ys n,find_const(xs++ys)n=
  match find_const xs n with Some ci=>Some ci|None=>find_const ys n end.
Proof.
  induction xs as[|ci xs ih];intros ys n;[reflexivity|].
  cbn[app find_const];destruct(Name_eqb(ci_name ci)n);[reflexivity|apply ih].
Qed.
Lemma indexed_above:forall env bound n,length(env_consts env)<=bound->
  I.indexedFind(I.make env)n bound=Env_find env n.
Proof.
  intros env bound n hb;unfold I.make;rewrite I.build_spec.
  unfold I.indexedFind;cbn[I.index].
  pose proof(I.get_spec(env_consts env)n)as he.
  destruct(I.getIndex(I.indexSpec(env_consts env))n)as[[counter ci]|]eqn:hg.
  - assert(hlt:Nat.ltb counter bound=true)by(apply Nat.ltb_lt;pose proof(I.get_bound _ _ _ _ hg);lia).
    rewrite hlt;exact he.
  - exact he.
Qed.
Theorem find:forall env new n,I.find(I.overlay(I.make env)new)n=
  Env_find(mkEnv(new++env_consts env)(env_tables env))n.
Proof.
  intros env new n;unfold I.overlay;unfold I.find;cbn[I.ovl I.visibleBelow].
  assert(ho:I.ovl(I.make env)=[])by(unfold I.make;rewrite I.build_spec;reflexivity).
  assert(hv:I.visibleBelow(I.make env)=length(env_consts env))by(unfold I.make;rewrite I.build_spec;reflexivity).
  rewrite ho,app_nil_r;unfold Env_find;cbn[env_consts];rewrite find_append.
  destruct new as[|ci rest].
  - change(I.indexedFind(I.make env)n(I.visibleBelow(I.make env))=Env_find env n).
    rewrite hv;apply indexed_above;lia.
  - destruct(find_const(ci::rest)n);[reflexivity|].
    change(I.indexedFind(I.make env)n(I.visibleBelow(I.make env)+length(ci::rest))=Env_find env n).
    rewrite hv;apply indexed_above;lia.
Qed.
Theorem singleton_push:forall env ci n,I.find(I.overlay(I.make env)[ci])n=I.find(I.push(I.make env)ci)n.
Proof. intros;rewrite find,I.push_make,I.make_find;reflexivity. Qed.
Theorem table:forall env new n,I.findTable(I.overlay(I.make env)new)n=
  Env_findTable(mkEnv(new++env_consts env)(env_tables env))n.
Proof.
  intros;unfold I.findTable,Env_findTable;rewrite find;
    destruct(Env_find(mkEnv(new++env_consts env)(env_tables env))n);[|reflexivity].
  unfold I.rawTable,I.overlay,I.make;rewrite I.build_spec;reflexivity.
Qed.
End SourceIndexOverlay.
Print Assumptions SourceIndexOverlay.singleton_push.
Print Assumptions SourceIndexOverlay.table.
