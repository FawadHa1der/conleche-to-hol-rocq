(** Actual cached constructor-field sort checks: each inference/sort
    query uses the canonical field frame, and successful bounds and
    large-Prop guards replay at one common finite pure fuel. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement
  SourceFrame CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedBinderSimulation CachedDeclarationChecks
  CachedBlockOps CachedBlockInstall CachedBlockQueries CachedFieldFrames BlockStageRefinement SourceIndex.
Import ListNotations.
Unset Implicit Arguments.
Module CachedFieldSortSimulation.
Import BlockInstallation SourceFrame CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module B:=InductiveBlocks.
Module K:=CachedBlockInstall.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel UniverseCompare.leq.
Definition gate(prop large:bool) s fv idx u:Result unit:=if negb prop then
  bind(liftFueled FieldUniverse(UniverseCompare.leq u s))(fun ok=>guard ok Invalid FieldUniverse)
  else if large then guard(B.levelIsProp u||existsb(exprEq fv)idx)Invalid LargePropElimination else ret tt.
Definition gateC(prop large:bool) s fv idx u:CheckCM unit:=if negb prop then
  bindC(CachedBlockOps.liftFueled FieldUniverse(UniverseCompare.leq u s))(fun ok=>CachedBlockOps.guard ok Invalid FieldUniverse)
  else if large then CachedBlockOps.guard(B.levelIsProp u||existsb(exprEq fv)idx)Invalid LargePropElimination else retC tt.
Lemma gate_lift:forall prop large s fv idx u,gateC prop large s fv idx u=lift(gate prop large s fv idx u).
Proof.
  intros;unfold gateC,gate;destruct prop,large;cbn[negb];try reflexivity.
  all:destruct(UniverseCompare.leq u s)as[[]|];reflexivity.
Qed.
Lemma monotone:forall mode f g,f<=g->forall env prop large u np fvs idx n,
  Refines(checkStructFieldSortsI(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))env prop large u np fvs idx n)
    (checkStructFieldSortsI(CoreReduction.checkerOps(CoreKnot.pureKnot mode g))env prop large u np fvs idx n).
Proof. intros;apply BlockStageRefinement.fields,checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem fields:forall n s prop large u np fvs idx us out,CSOK mode env s->CachedFieldFrames.Fields np fvs->
  K.checkStructFieldSortsI(CachedBlockQueries.operations r)(SourceIndex.make env)prop large u np fvs idx n s=ret(us,out)->
  CSOK mode env out/\exists fuel,checkStructFieldSortsI(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env prop large u np fvs idx n=ret us.
Proof.
  intro n;induction n as[|n ih];intros s prop large u np fvs idx us out hs frames hr;cbn[K.checkStructFieldSortsI]in hr.
  - inversion hr;subst;split;[exact hs|exists 0;reflexivity].
  - apply bind_run in hr as[fv[post[hfv hr]]];apply lift_run in hfv as[hfv he];subst post;apply unwrap_ok in hfv.
    apply bind_run in hr as[ty[post[ht hr]]];apply bind_run in hr as[v[post'[hv hr]]].
    apply bind_run in hr as[[][post''[hg hr]]].
    change(gateC prop large u fv idx v post'=ret(tt,post''))in hg;rewrite gate_lift in hg;apply lift_run in hg as[hg he];subst post''.
    apply bind_run in hr as[rest[final[hrst hr]]];inversion hr;subst us out.
    destruct(CachedFramedCalls.inference mode env r calls s(np+n)(fvarTypeD fv)hs(frames n fv hfv)ty post ht)as[hp[hft[ft hft']]].
    destruct(CachedBinderSimulation.sort mode env r calls post(np+n)ty v post' hp hft hv)as[hp'[fvFuel hfvFuel]].
    destruct(ih post' prop large u np fvs idx rest final hp' frames hrst)as[ho[fr hfr]].
    split;[exact ho|exists(Nat.max ft(Nat.max fvFuel fr))];cbn[checkStructFieldSortsI];rewrite hfv;cbn[unwrap bind ret CoreReduction.checkerOps opInfer opEnsureSort].
    change(CoreReduction.infer(CoreKnot.pureKnot mode ft)env(np+n)(fvarTypeD fv)=ret ty)in hft'.
    rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots ft(Nat.max ft(Nat.max fvFuel fr))ltac:(lia)mode)env(np+n)(fvarTypeD fv)ty hft');cbn[bind ret].
    unfold CoreReduction.ensureSort;rewrite(normal_refines _ _(CoreFuelMonotonicity.all_slots fvFuel(Nat.max ft(Nat.max fvFuel fr))ltac:(lia)mode)env(np+n)ty(ESort v)hfvFuel);cbn[bind ret].
    fold(gate prop large u fv idx v);rewrite hg;cbn[bind ret].
    rewrite(monotone mode fr(Nat.max ft(Nat.max fvFuel fr))ltac:(lia)env prop large u np fvs idx n rest hfr);reflexivity.
Qed.
End Simulation.
Print Assumptions fields.
End CachedFieldSortSimulation.
