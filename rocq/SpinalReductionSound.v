(** The source bulk beta/iota spine reproduces the original core's nested
    applications at some finite fuel. A loop continuation is replaced by
    actual core runs using its proved witness for each invoked residual. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot MajorPreparation
  SpinalReduction SpinalReductionSplit.
Import ListNotations.
Unset Implicit Arguments.
Module SpinalReductionSound.
Import BlockInstallation CoreReduction CoreKnot SpinalReduction SpinalReductionSplit.
Local Opaque whnfLoopFuel whnfCoreLoopFuel checkFuel.
Theorem spine_reversed:forall reversed mode env cheap d head normalized v hfuel fuel,
  atCore mode hfuel env cheap d head=ret normalized ->
  whnfApp mode(pureKnot mode fuel)env d(atCore mode fuel env cheap d)normalized(rev reversed)=ret v ->
  exists f,atCore mode f env cheap d(mkAppN head(rev reversed))=ret v.
Proof.
  induction reversed as[|a reversed ih];intros mode env cheap d head normalized v hfuel fuel hh hr.
  - inversion hr;subst;exists hfuel;exact hh.
  - cbn[rev]in hr;destruct(spine_split(rev reversed)mode fuel env cheap d normalized a v hr)as[fs[w[hp hs]]].
    destruct(ih mode env cheap d head normalized w hfuel fs hh hp)as[fh hhead].
    exists(S(Nat.max fh fs));cbn[rev];rewrite append_one.
    change(whnfCoreBody mode(pureKnot mode(Nat.max fh fs))env cheap d(EApp(mkAppN head(rev reversed))a)=ret v).
    rewrite body_app.
    pose proof(core_mono mode fh(Nat.max fh fs)env cheap d(mkAppN head(rev reversed))w(Nat.le_max_l fh fs)hhead)as hh'.
    unfold atCore in hh';rewrite hh'.
    exact(app_mono mode fs(Nat.max fh fs)env cheap d w a v(Nat.le_max_r fh fs)hs).
Qed.
Theorem spine:forall args mode env cheap d head normalized v hfuel fuel,
  atCore mode hfuel env cheap d head=ret normalized ->
  whnfApp mode(pureKnot mode fuel)env d(atCore mode fuel env cheap d)normalized args=ret v ->
  exists f,atCore mode f env cheap d(mkAppN head args)=ret v.
Proof.
  intros;pose proof(spine_reversed(rev args)mode env cheap d head normalized v hfuel fuel H)as hs.
  rewrite rev_involutive in hs;exact(hs H0).
Qed.
Definition ContinuationSound mode env cheap d(k:Expr->Result Expr):Prop:=
  forall e v,k e=ret v ->exists fuel,atCore mode fuel env cheap d e=ret v.
Theorem continuation:forall args mode env cheap d fuel k,
  ContinuationSound mode env cheap d k ->forall head v,
  whnfApp mode(pureKnot mode fuel)env d k head args=ret v ->
  exists f,whnfApp mode(pureKnot mode f)env d(atCore mode f env cheap d)head args=ret v.
Proof.
  induction args as[|a args ih];intros mode env cheap d fuel k hk head v hr.
  - exists fuel;exact hr.
  - assert(nonlam:forall h,(forall A B,h<>ELam A B) ->
      whnfApp mode(pureKnot mode fuel)env d k h(a::args)=ret v ->
      exists f,whnfApp mode(pureKnot mode f)env d(atCore mode f env cheap d)h(a::args)=ret v).
    { intros h hn hrun;rewrite spine_nonlam in hrun by exact hn.
      destruct(MajorPreparation.runIota mode(majorCalls(pureKnot mode fuel))env d(EApp h a))as[err|[next|]]eqn:hi;[discriminate| |].
      - cbn[bind ret]in hrun;destruct(hk(mkAppN next args)v hrun)as[f hf].
        exists(Nat.max fuel f);rewrite spine_nonlam by exact hn.
        rewrite(iota_mono mode fuel(Nat.max fuel f)env d(EApp h a)(Some next)(Nat.le_max_l fuel f)hi);cbn[bind ret].
        exact(core_mono mode f(Nat.max fuel f)env cheap d(mkAppN next args)v(Nat.le_max_r fuel f)hf).
      - cbn[bind ret]in hrun;destruct(ih mode env cheap d fuel k hk(EApp h a)v hrun)as[f hf].
        exists(Nat.max fuel f);rewrite spine_nonlam by exact hn.
        rewrite(iota_mono mode fuel(Nat.max fuel f)env d(EApp h a)None(Nat.le_max_l fuel f)hi);cbn[bind ret].
        exact(spine_mono mode f(Nat.max fuel f)env cheap d args(EApp h a)v(Nat.le_max_r fuel f)hf). }
    destruct head;try(apply nonlam;[intros;discriminate|exact hr]).
    destruct(hk(peelTerm head2[a]args)v hr)as[f hf];exists f;exact hf.
Qed.
Theorem spine_with_continuation:forall args mode env cheap d fuel k,
  ContinuationSound mode env cheap d k ->forall head normalized v hfuel,
  atCore mode hfuel env cheap d head=ret normalized ->
  whnfApp mode(pureKnot mode fuel)env d k normalized args=ret v ->
  exists f,atCore mode f env cheap d(mkAppN head args)=ret v.
Proof.
  intros;destruct(continuation args mode env cheap d fuel k H normalized v H1)as[f hf].
  exact(spine args mode env cheap d head normalized v hfuel f H0 hf).
Qed.
End SpinalReductionSound.
Print Assumptions SpinalReductionSound.spine_with_continuation.
