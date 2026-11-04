(** Actual first-binder cached inference entry paths, connected through
    telescope simulation to successful runs of the original pure knot. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall ListInstantiation
  CoreReduction CoreKnot ResultRefinement CoreFuelMonotonicity SourceFrame SourceReduction
  BinderAbstraction BinderInference PiBinderInference CachedState CachedInvariant
  CachedCoreCalls CachedFramedCalls CachedBinderInference CachedBinderSimulation.
Import ListNotations.
Unset Implicit Arguments.
Module CachedBinderFront.
Import BlockInstallation ListInstantiation SourceFrame CachedState CachedInvariant ResultRefinement.
Definition lambda r peel d ty body:CheckCM Expr:=bindC(CachedCoreCalls.infer r d ty)(fun tty=>
  bindC(CachedBinderInference.ensureSortI r d tty)(fun _=>
    CachedBinderInference.lamsI r d peel body 1[EFVar d ty][ty])).
Definition pi r peel d ty body:CheckCM Expr:=bindC(CachedCoreCalls.infer r d ty)(fun tty=>
  bindC(CachedBinderInference.ensureSortI r d tty)(fun u=>
    CachedBinderInference.pisI r d peel body 1[EFVar d ty][u])).
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem lambda_reproduced:forall peel s d ty body v out,
  CSOK mode env s ->Frame d(ELam ty body) ->lambda r peel d ty body s=ret(v,out) ->
  CSOK mode env out /\exists fuel,CoreReduction.infer(CoreKnot.pureKnot mode fuel)env d(ELam ty body)=ret v.
Proof.
  intros peel s d ty body v out hs hf hr;unfold lambda,bindC in hr.
  apply bind_ok in hr as[[tty post][hi hr]];cbn[fst snd]in hr.
  apply bind_ok in hr as[[u post'][hu hr]];cbn[fst snd]in hr.
  apply SourceReduction.frame_lam in hf as[ht[hw[hb hl]]].
  destruct(CachedFramedCalls.inference mode env r calls s d ty hs ht tty post hi)as[hp[htty[fi hfi]]].
  destruct(CachedBinderSimulation.sort mode env r calls post d tty u post' hp htty hu)as[hp'[fu hfu]].
  assert(hopen:Frame(d+1)(instantiateList body(rev[EFVar d ty])0)).
  { cbn[rev app];rewrite BulkFold.BulkFold.cons;change(Frame(d+1)(instantiate1 body(EFVar d ty)0));replace(d+1)with(S d)by lia;apply frame_open;assumption. }
  destruct(CachedBinderSimulation.lams mode env r calls peel post' d body 1[EFVar d ty][ty]v out hp' hopen hr)as[ho[fr hfr]].
  destruct(BinderInference.lams_reproduced peel mode env d body 1[EFVar d ty][ty]fr v eq_refl hfr)as[fb[bt[hbt hv]]].
  rewrite BulkFold.BulkFold.cons in hbt.
  cbn[BinderAbstraction.wrap]in hv;rewrite Nat.add_0_r in hv;subst v.
  split;[exact ho|exists(S(Nat.max(Nat.max fi fu)fb))].
  apply(BinderInference.lambda_run mode env d ty body tty u bt(Nat.max fi fu)fb).
  - exact(full_refines _ _(CoreFuelMonotonicity.all_slots fi(Nat.max fi fu)(Nat.le_max_l fi fu)mode)env d ty tty hfi).
  - exact(normal_refines _ _(CoreFuelMonotonicity.all_slots fu(Nat.max fi fu)(Nat.le_max_r fi fu)mode)env d tty(ESort u)hfu).
  - replace(S d)with(d+1)by lia;exact hbt.
Qed.
Theorem pi_reproduced:forall peel s d ty body v out,
  CSOK mode env s ->Frame d(EForall ty body) ->pi r peel d ty body s=ret(v,out) ->
  CSOK mode env out /\exists fuel,CoreReduction.infer(CoreKnot.pureKnot mode fuel)env d(EForall ty body)=ret v.
Proof.
  intros peel s d ty body v out hs hf hr;unfold pi,bindC in hr.
  apply bind_ok in hr as[[tty post][hi hr]];cbn[fst snd]in hr.
  apply bind_ok in hr as[[u post'][hu hr]];cbn[fst snd]in hr.
  apply SourceReduction.frame_pi in hf as[ht[hw[hb hl]]].
  destruct(CachedFramedCalls.inference mode env r calls s d ty hs ht tty post hi)as[hp[htty[fi hfi]]].
  destruct(CachedBinderSimulation.sort mode env r calls post d tty u post' hp htty hu)as[hp'[fu hfu]].
  assert(hopen:Frame(d+1)(instantiateList body(rev[EFVar d ty])0)).
  { cbn[rev app];rewrite BulkFold.BulkFold.cons;change(Frame(d+1)(instantiate1 body(EFVar d ty)0));replace(d+1)with(S d)by lia;apply frame_open;assumption. }
  destruct(CachedBinderSimulation.pis mode env r calls peel post' d body 1[EFVar d ty][u]v out hp' hopen hr)as[ho[fr hfr]].
  destruct(PiBinderInference.reproduced peel mode env d body 1[EFVar d ty][u]fr v eq_refl ltac:(lia)hfr)as[fb[bt[hbt hv]]].
  rewrite BulkFold.BulkFold.cons in hbt.
  cbn[PiBinderInference.wrap]in hv;rewrite Nat.add_0_r in hv.
  apply bind_ok in hv as[w[hwv hv]];inversion hv;subst v.
  split;[exact ho|exists(S(Nat.max(Nat.max fi fu)fb))].
  apply(PiBinderInference.forall_run mode env d ty body tty u bt w(Nat.max fi fu)fb).
  - exact(full_refines _ _(CoreFuelMonotonicity.all_slots fi(Nat.max fi fu)(Nat.le_max_l fi fu)mode)env d ty tty hfi).
  - unfold CoreReduction.ensureSort;rewrite(normal_refines _ _(CoreFuelMonotonicity.all_slots fu(Nat.max fi fu)(Nat.le_max_r fi fu)mode)env d tty(ESort u)hfu);reflexivity.
  - replace(S d)with(d+1)by lia;exact hbt.
  - replace(S d)with(d+1)by lia;exact hwv.
Qed.
End Simulation.
End CachedBinderFront.
Print Assumptions CachedBinderFront.lambda_reproduced.
Print Assumptions CachedBinderFront.pi_reproduced.
