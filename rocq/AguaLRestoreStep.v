(** Compositional equations for actual command execution with caller-locals
    restoration. Calls remain concrete interpreter calls, including errors. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLCallReframe.
Import ListNotations X64Words AguaL AguaLCallReframe.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLRestoreStep.
Fixpoint assignLocals ls slots values:=match slots with
 |[]=>ls|slot::rest=>assignLocals(fun i=>if Nat.eqb i slot then hd(W 0)values else ls i)rest(tl values)end.
Lemma set_locs_state m ls slots values:
 setLocs(State m ls)slots values=State m(assignLocals ls slots values).
Proof. revert ls values;induction slots;intros;cbn[setLocs assignLocals setLoc heap locals];[reflexivity|apply IHslots]. Qed.
Definition restoreStep p k code s ls:=
 r<-step p k code(State(heap s)ls);;let '(signal,after):=r in Ok(retVal signal,State(heap after)(locals s)).
Lemma restore_call p k slots name args tail s ls values:
 evalArgs args(State(heap s)ls)=Ok values->
 restoreStep p k(Seq(Call slots name args)tail)s ls=
 (r<-invoke p k name values s;;let '(output,after):=r in restoreStep p k tail after(assignLocals ls slots output)).
Proof.
 intro Args;unfold restoreStep;cbn[step];rewrite Args;cbn[bind].
 unfold invoke;cbn[heap];destruct(lookup p name)as[fd|];[|reflexivity].
 destruct(k(body fd)(State(heap s)(localsInit values)))as[[signal last]|error];cbn[bind heap locals];[|reflexivity].
 rewrite set_locs_state;reflexivity.
Qed.
Lemma restore_return p k args s ls values:
 evalArgs args(State(heap s)ls)=Ok values->restoreStep p k(Return args)s ls=Ok(values,s).
Proof. intro Args;unfold restoreStep;cbn[step];rewrite Args;destruct s;reflexivity. Qed.
Lemma restore_ite p k condition yes no s ls test:
 evalC condition(State(heap s)ls)=Ok test->
 restoreStep p k(Ite condition yes no)s ls=if test then restoreStep p k yes s ls else restoreStep p k no s ls.
Proof. intro Condition;unfold restoreStep;cbn[step];rewrite Condition;destruct test;reflexivity. Qed.
Lemma restore_ite_sequence p k condition yes no tail s ls test:
 evalC condition(State(heap s)ls)=Ok test->
 restoreStep p k(Seq(Ite condition yes no)tail)s ls=
 if test then restoreStep p k(Seq yes tail)s ls else restoreStep p k(Seq no tail)s ls.
Proof. intro Condition;unfold restoreStep;cbn[step];rewrite Condition;destruct test;reflexivity. Qed.
Lemma restore_guard p k condition code tail s ls test:
 evalC condition(State(heap s)ls)=Ok test->
 restoreStep p k(Seq(Ite condition(Stop(Const code))Skip)tail)s ls=
 if test then Error(Aborted code)else restoreStep p k tail s ls.
Proof. intro Condition;unfold restoreStep;cbn[step];rewrite Condition;destruct test;reflexivity. Qed.
Lemma restore_call_return p k slot name args s ls values:
 evalArgs args(State(heap s)ls)=Ok values->
 restoreStep p k(Seq(Call[slot]name args)(Return[Var slot]))s ls=firstCallResult(invoke p k name values s).
Proof.
 intro Args;rewrite(restore_call p k[slot]name args(Return[Var slot])s ls values Args).
 destruct(invoke p k name values s)as[[output after]|error];cbn[bind firstCallResult];[|reflexivity].
 apply restore_return;cbn[evalArgs evalE bind locals assignLocals];now rewrite Nat.eqb_refl.
Qed.
End AguaLRestoreStep.
Print Assumptions AguaLRestoreStep.restore_call.
