(** Prefix views of the actual installation-counter index. Freshness is
    essential: hiding the newest duplicate would not expose its older copy.
    Accepted installs establish the distinct-name premise separately. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceIndex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceIndexPrefix.
Module I:=SourceIndex.
Definition prefix env k:=mkEnv(skipn(length(env_consts env)-k)(env_consts env))(env_tables env).
Fixpoint visibleFind cs k n:=match cs with
  | []=>None|ci::rest=>if Name_eqb(ci_name ci)n then
      if Nat.ltb(length rest)k then Some ci else None else visibleFind rest k n end.
Lemma indexed_visible : forall cs k n,
  (match I.getIndex(I.indexSpec cs)n with
    |Some(counter,ci)=>if Nat.ltb counter k then Some ci else None|None=>None end)=visibleFind cs k n.
Proof.
  induction cs as[|ci cs ih];intros k n;[reflexivity|].
  cbn[I.indexSpec I.getIndex visibleFind];destruct(Name_eqb(ci_name ci)n);[reflexivity|apply ih].
Qed.
Lemma absent : forall cs n,~In n(map ci_name cs) ->find_const cs n=None.
Proof.
  induction cs as[|ci cs ih];intros n hn;[reflexivity|].
  cbn[find_const];destruct(Name_eqb(ci_name ci)n)eqn:he.
  - apply Name_eqb_eq in he;exfalso;apply hn;left;exact he.
  - apply ih;intro hi;apply hn;right;exact hi.
Qed.
Lemma absent_skip : forall cs n off,~In n(map ci_name cs) ->find_const(skipn off cs)n=None.
Proof.
  intros cs n off;revert cs;induction off as[|off ih];intros cs hn.
  - apply absent;exact hn.
  - destruct cs as[|ci cs];[reflexivity|].
    apply ih;intro hi;apply hn;right;exact hi.
Qed.
Theorem visible_prefix : forall cs,NoDup(map ci_name cs) ->forall k n,
  visibleFind cs k n=find_const(skipn(length cs-k)cs)n.
Proof.
  induction cs as[|ci cs ih];intros hn k n;[reflexivity|].
  inversion hn as[|nm names habs htail];subst nm names.
  cbn[visibleFind length].
  destruct(Nat.leb k(length cs))eqn:hle.
  - apply Nat.leb_le in hle.
    assert(hsub:S(length cs)-k=S(length cs-k))by lia;rewrite hsub;cbn[skipn].
    assert(hlt:Nat.ltb(length cs)k=false)by(apply Nat.ltb_ge;lia);rewrite hlt.
    destruct(Name_eqb(ci_name ci)n)eqn:he.
    + apply Name_eqb_eq in he;subst n;symmetry;apply absent_skip;exact habs.
    + apply ih;exact htail.
  - apply Nat.leb_gt in hle.
    assert(hsub:S(length cs)-k=0)by lia;rewrite hsub;cbn[skipn find_const].
    assert(hlt:Nat.ltb(length cs)k=true)by(apply Nat.ltb_lt;lia);rewrite hlt.
    destruct(Name_eqb(ci_name ci)n);[reflexivity|].
    rewrite(ih htail k n);assert(ht:length cs-k=0)by lia;rewrite ht;reflexivity.
Qed.
Theorem find_prefix : forall env,NoDup(map ci_name(env_consts env)) ->forall k n,
  I.find(I.restrictTo(I.make env)k)n=Env_find(prefix env k)n.
Proof.
  intros env hn k n;unfold I.make;rewrite I.build_spec.
  change((match I.getIndex(I.indexSpec(env_consts env))n with
    |Some(counter,ci)=>if Nat.ltb counter k then Some ci else None|None=>None end)=
    find_const(skipn(length(env_consts env)-k)(env_consts env))n).
  rewrite indexed_visible;apply visible_prefix;exact hn.
Qed.
Theorem table_prefix : forall env,NoDup(map ci_name(env_consts env)) ->forall k n,
  I.findTable(I.restrictTo(I.make env)k)n=Env_findTable(prefix env k)n.
Proof.
  intros env hn k n;unfold I.findTable,Env_findTable;rewrite(find_prefix env hn k n).
  destruct(Env_find(prefix env k)n);[|reflexivity].
  unfold I.rawTable,I.make;rewrite I.build_spec;reflexivity.
Qed.
Theorem projection_prefix : forall env,NoDup(map ci_name(env_consts env)) ->forall k n i,
  I.findProj(I.restrictTo(I.make env)k)n i=Env_findProj(prefix env k)n i.
Proof. intros;unfold I.findProj,Env_findProj;rewrite table_prefix by assumption;reflexivity. Qed.
End SourceIndexPrefix.
Print Assumptions SourceIndexPrefix.find_prefix.
Print Assumptions SourceIndexPrefix.projection_prefix.
