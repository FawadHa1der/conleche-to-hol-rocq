(** The actual phase-B pending record, prefix restriction, fresh-state
    checks and ordered result collector. Arrays have finite-list value
    semantics here; invalid or absent worker slots are internal driver
    failures, never successful input verdicts. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreKnot SourceIndex SourceCheckerSplit CachedState CachedExecutable CachedIndexedValues.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPending.
Import BlockInstallation CachedState.
Local Opaque CoreKnot.checkFuel.
Record Pending:=mkPending{group:SourceCheckerSplit.ValueGroup;position:nat;visibility:nat}.
Definition check mode fe pc:CheckCM unit:=bindC flushC(fun _=>
  let view:=SourceIndex.restrictTo fe(visibility pc)in
  CachedIndexedValues.group(CachedExecutable.core mode view)view(group pc)).
Inductive Failure:=CheckFailure(error:BlockError)(pos:nat)
  |WrongRecord(pos slot actual:nat)|MissingRecord(pos slot:nat)|AndPinFailure(pos:nat).
Definition Result A:=(Failure+A)%type.
Definition fresh mode fe pc:Result unit:=match check mode fe pc empty with
  |inl e=>inl(CheckFailure e(position pc))|inr _=>inr tt end.
Fixpoint walk mode fe pcs:Result unit:=match pcs with
  |[]=>inr tt|pc::rest=>match fresh mode fe pc with inl e=>inl e|inr _=>walk mode fe rest end end.
Definition worker mode fe k pc:Result nat:=match fresh mode fe pc with inl e=>inl e|inr _=>inr k end.
Fixpoint collect(pcs:list Pending)(tab:list(option(Result nat)))j:Result unit:=match pcs with
  |[]=>inr tt|pc::rest=>match tab with
    |Some(inr k)::tail=>if k=?j then collect rest tail(S j)else inl(WrongRecord(position pc)j k)
    |Some(inl e)::_=>inl e|_=>inl(MissingRecord(position pc)j)end end.
Fixpoint results mode fe pcs j:=match pcs with
  |[]=>[]|pc::rest=>Some(worker mode fe j pc)::results mode fe rest(S j)end.
Theorem fresh_reference:forall mode fe pc,
  check mode fe pc empty=CachedIndexedValues.runGroup mode(SourceIndex.restrictTo fe(visibility pc))(group pc).
Proof. reflexivity. Qed.
Theorem fresh_success:forall mode fe pc,fresh mode fe pc=inr tt<->
  exists out,check mode fe pc empty=ret(tt,out).
Proof.
  intros;unfold fresh;destruct(check mode fe pc empty)as[e|[[]out]]eqn:hr;split;
    [discriminate|intros[post h];discriminate|intro;exists out;reflexivity|intro;reflexivity].
Qed.
Theorem walk_success:forall pcs mode fe,walk mode fe pcs=inr tt<->
  Forall(fun pc=>exists out,check mode fe pc empty=ret(tt,out))pcs.
Proof.
  induction pcs as[|pc pcs ih];intros mode fe;[split;[intro;constructor|intro;reflexivity]|].
  cbn[walk];destruct(fresh mode fe pc)as[e|[]]eqn:hc.
  - split;[discriminate|intro hs;inversion hs;subst;apply fresh_success in H1;rewrite hc in H1;discriminate].
  - rewrite ih;split;[intro hs;constructor;[apply fresh_success;exact hc|exact hs]|intro hs;inversion hs;subst;assumption].
Qed.
Theorem collection:forall pcs mode fe j,collect pcs(results mode fe pcs j)j=walk mode fe pcs.
Proof.
  induction pcs as[|pc pcs ih];intros mode fe j;[reflexivity|].
  cbn[results collect walk];unfold worker;destruct(fresh mode fe pc)as[e|[]];[reflexivity|rewrite Nat.eqb_refl;apply ih].
Qed.
Theorem collection_success:forall pcs mode fe j,collect pcs(results mode fe pcs j)j=inr tt<->
  Forall(fun pc=>exists out,check mode fe pc empty=ret(tt,out))pcs.
Proof. intros;rewrite collection;apply walk_success. Qed.
Theorem first_failure:forall before pc after mode fe error,
  Forall(fun item=>fresh mode fe item=inr tt)before->fresh mode fe pc=inl error->
  walk mode fe(before++pc::after)=inl error.
Proof.
  intros before;induction before as[|item before ih];intros pc after mode fe error hb hf;
    [cbn[app walk];rewrite hf;reflexivity|].
  inversion hb;subst;cbn[app walk];rewrite H1;apply ih;assumption.
Qed.
Theorem missing_slot:forall pc pcs j,collect(pc::pcs)[]j=inl(MissingRecord(position pc)j).
Proof. reflexivity. Qed.
Theorem wrong_slot:forall pc pcs tail j k,k<>j->
  collect(pc::pcs)(Some(inr k)::tail)j=inl(WrongRecord(position pc)j k).
Proof. intros;cbn[collect];apply Nat.eqb_neq in H;rewrite H;reflexivity. Qed.
End CachedPending.
Print Assumptions CachedPending.collection_success.
Print Assumptions CachedPending.first_failure.
