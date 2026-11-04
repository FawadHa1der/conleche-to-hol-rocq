(** Exact cached list comparison, recursor pins and canonical-index checks.
    The index comparison inputs are proved framed from the actual residual
    telescope; successful calls retain CSOK and a finite pure witness. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall IotaExecution CoreReduction CoreKnot
  ResultRefinement CoreFuelMonotonicity IotaRefinement SourceFrame SourceReduction SourceSpines
  CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedPrimitiveSyntax CachedTelescopeSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module CachedIotaLists.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement.
Fixpoint defEqListI r d xs ys:CheckCM bool:=match xs,ys with
  |[],[]=>retC true|a::xs,b::ys=>bindC(CachedCoreCalls.defeq r d a b)(fun ok=>
    if ok then defEqListI r d xs ys else retC false)|_,_=>retC false end.
Fixpoint pinArgsI lps us args t ps:CheckCM(list Expr):=match ps with
  |[]=>retC[]|p::ps=>bindC(CachedPrimitiveSyntax.instLevelParamsM lps us p)(fun pi=>
    bindC(CachedTelescopeSyntax.instSpineM args t pi)(fun v=>
    bindC(pinArgsI lps us args t ps)(fun vs=>retC(v::vs))))end.
Definition indexI r d mI rP cnP ty args idx:CheckCM bool:=
  if Nat.eqb mI rP then retC true else bindC(CachedTelescopeSyntax.piResidualM ty args)(fun residual=>
    match residual with Some e=>defEqListI r d(skipn cnP(getAppArgs e))idx|None=>retC false end).
Theorem pins:forall ps lps us args t s,pinArgsI lps us args t ps s=
  ret(map(fun p=>IotaExecution.instSpine args t(instantiateLevels lps us p))ps,s).
Proof.
  induction ps;intros;[reflexivity|].
  cbn[pinArgsI map];unfold bindC;rewrite CachedPrimitiveSyntax.level_wrapper;cbn[bind ret fst snd].
  unfold CachedTelescopeSyntax.instSpineM;rewrite CachedTelescopeSyntax.spine_correct;cbn[retC bind ret fst snd].
  rewrite IHps;reflexivity.
Qed.
Theorem residual_frame:forall args d ty out,Frame d ty ->Forall(Frame d)args ->
  IotaExecution.piResidual ty args=Some out ->Frame d out.
Proof.
  induction args as[|a args ih];intros d ty out ht hs hr.
  - inversion hr;subst;exact ht.
  - inversion hs;subst;destruct ty;try discriminate.
    apply SourceReduction.frame_pi in ht as[hd[hw[hb hl]]].
    eapply ih;[apply frame_instantiate;[exact hw|exact hb|exact hl|eassumption]|eassumption|exact hr].
Qed.
Lemma skip_frames:forall d xs,Forall(Frame d)xs ->forall n,Forall(Frame d)(skipn n xs).
Proof. intros d xs hs;induction hs;intros[|n];cbn[skipn];try constructor;auto. Qed.
Lemma args_frame:forall d e,Frame d e ->Forall(Frame d)(getAppArgs e).
Proof.
  intros d e he;pose proof(proj1(SourceSpines.frame(getAppArgs e)d(getAppFn e)))as hf.
  rewrite mkAppN_getApp in hf;exact(proj2(hf he)).
Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem list_comparison:forall xs ys s d v out,CSOK mode env s ->Forall(Frame d)xs ->Forall(Frame d)ys ->
  defEqListI r d xs ys s=ret(v,out) ->CSOK mode env out /\exists fuel,
  IotaExecution.defEqList(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env d xs ys=ret v.
Proof.
  induction xs as[|a xs ih];intros[|b ys]s d v out hs hx hy hr;
    try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  inversion hx as[|? ? ha hxs];subst;inversion hy as[|? ? hb hys];subst.
  cbn[defEqListI]in hr;unfold bindC in hr;apply bind_ok in hr as[[ok post][hc hr]];cbn[fst snd]in hr.
  destruct(CachedFramedCalls.comparison mode env r calls s d a b hs ha hb ok post hc)as[hp[fc hfc]].
  destruct ok.
  - destruct(ih ys post d v out hp hxs hys hr)as[ho[fr hfr]].
    split;[exact ho|exists(Nat.max fc fr)];cbn[IotaExecution.defEqList CoreReduction.checkerOps opDefEq].
    rewrite(equal_refines _ _(CoreFuelMonotonicity.all_slots fc(Nat.max fc fr)(Nat.le_max_l fc fr)mode)env d a b true hfc);cbn[bind ret].
    exact(IotaRefinement.list_equality _ _(checker_refines _ _(CoreFuelMonotonicity.all_slots fr(Nat.max fc fr)(Nat.le_max_r fc fr)mode))xs ys env d v hfr).
  - inversion hr;subst;split;[exact hp|exists fc].
    cbn[IotaExecution.defEqList CoreReduction.checkerOps opDefEq];cbn in hfc;rewrite hfc;reflexivity.
Qed.
Theorem canonical_index:forall s d mI rP cnP ty args idx v out,
  CSOK mode env s ->Frame d ty ->Forall(Frame d)args ->Forall(Frame d)idx ->
  indexI r d mI rP cnP ty args idx s=ret(v,out) ->CSOK mode env out /\exists fuel,
  IotaExecution.iotaIndexOk(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env d mI rP cnP ty args idx=ret v.
Proof.
  intros s d mI rP cnP ty args idx v out hs ht ha hi hr;unfold indexI in hr;unfold IotaExecution.iotaIndexOk.
  destruct(Nat.eqb mI rP);[inversion hr;subst;split;[exact hs|exists 0;reflexivity]|].
  unfold CachedTelescopeSyntax.piResidualM,bindC in hr;rewrite CachedTelescopeSyntax.residual_correct in hr;cbn[retC bind ret fst snd]in hr.
  destruct(IotaExecution.piResidual ty args)as[residual|]eqn:hres.
  - apply(list_comparison(skipn cnP(getAppArgs residual))idx s d v out hs);[|exact hi|exact hr].
    apply skip_frames,args_frame;exact(residual_frame args d ty residual ht ha hres).
  - inversion hr;subst;split;[exact hs|exists 0;reflexivity].
Qed.
End Simulation.
End CachedIotaLists.
Print Assumptions CachedIotaLists.pins.
Print Assumptions CachedIotaLists.canonical_index.
