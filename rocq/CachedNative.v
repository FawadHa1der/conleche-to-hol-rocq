(** Actual indexed native-Nat dispatch with left-to-right normalization.
    The second operand is queried only after the first returns a raw Nat.
    The unsupported capability branch retains its real decline outcome. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreLiterals CoreNative
  CoreReduction CoreKnot ResultRefinement CoreFuelMonotonicity SourceFrame SourceReduction
  CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedGuards CachedIndexedInference.
Import ListNotations.
Unset Implicit Arguments.
Module CachedNative.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement.
Definition natOpStoredF fe c:=match SourceIndex.find fe c with Some(CIDefn _ _ _)=>true|_=>false end.
Definition unary(r:CachedCoreCalls.CoreFnsI)d a:CheckCM(option Expr):=
  bindC(CachedCoreCalls.whnf r d a)(fun w=>retC(match CachedGuards.rawNatLitC w with
    |Some n=>Some(ELit(LitNat(n+1)))|None=>None end)).
Definition binary(r:CachedCoreCalls.CoreFnsI)d(finish:nat->nat->Result(option Expr))a b:CheckCM(option Expr):=
  bindC(CachedCoreCalls.whnf r d a)(fun wa=>match CachedGuards.rawNatLitC wa with
    |None=>retC None|Some na=>bindC(CachedCoreCalls.whnf r d b)(fun wb=>match CachedGuards.rawNatLitC wb with
      |None=>retC None|Some nb=>fun s=>bind(finish na nb)(fun v=>ret(v,s))end)end).
Definition pureUnary ops env d a:=w<-opWhnf ops env d a;;match CoreLiterals.rawNatLit w with
  |Some n=>ret(Some(ELit(LitNat(n+1))))|None=>ret None end.
Definition pureBinary ops env d(finish:nat->nat->Result(option Expr))a b:=
  wa<-opWhnf ops env d a;;match CoreLiterals.rawNatLit wa with
  |None=>ret None|Some na=>wb<-opWhnf ops env d b;;match CoreLiterals.rawNatLit wb with
    |None=>ret None|Some nb=>finish na nb end end.
Definition reduceNatI r fe d e:CheckCM(option Expr):=match e with
  |EApp(EConst c[])a=>if Name_eqb c natSuccName&&CachedIndexedInference.natLitSupportedF fe then unary r d a else retC None
  |EApp(EApp(EConst c[])a)b=>
    if Name_mem c CoreNative.binaryNames&&natOpStoredF fe c then binary r d(fun na nb=>ret(CoreNative.natOpResult c na nb))a b
    else if Name_mem c CoreNative.natOpWfNames&&CachedIndexedInference.natLitSupportedF fe then
      binary r d(fun _ _=>fail Unsupported NativeNatUnsupported)a b else retC None
  |_=>retC None end.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem unary_simulation:forall s d a v out,CSOK mode env s ->Frame d a ->unary r d a s=ret(v,out) ->
  CSOK mode env out /\exists fuel,pureUnary(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env d a=ret v.
Proof.
  intros s d a v out hs ha hr;unfold unary,bindC in hr;apply bind_ok in hr as[[w post][hw hr]];cbn[fst snd]in hr.
  inversion hr;subst;destruct(CachedFramedCalls.normal mode env r calls s d a hs ha w out hw)as[ho[hwf[f hf]]].
  split;[exact ho|exists f];unfold pureUnary;cbn[CoreReduction.checkerOps opWhnf unaryCall]in *;rewrite hf;cbn[bind ret].
  rewrite <-CachedGuards.raw_nat;destruct(CachedGuards.rawNatLitC w);reflexivity.
Qed.
Theorem binary_simulation:forall s d finish a b v out,CSOK mode env s ->Frame d a ->Frame d b ->
  binary r d finish a b s=ret(v,out) ->CSOK mode env out /\exists fuel,
    pureBinary(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env d finish a b=ret v.
Proof.
  intros s d finish a b v out hs ha hb hr;unfold binary,bindC in hr;apply bind_ok in hr as[[wa post][hwa hr]];cbn[fst snd]in hr.
  destruct(CachedFramedCalls.normal mode env r calls s d a hs ha wa post hwa)as[hp[hwaF[fa hfa]]].
  destruct(CachedGuards.rawNatLitC wa)as[na|]eqn:hna.
  - apply bind_ok in hr as[[wb post'][hwb hr]];cbn[fst snd]in hr.
    destruct(CachedFramedCalls.normal mode env r calls post d b hp hb wb post' hwb)as[hp'[hwbF[fb hfb]]].
    destruct(CachedGuards.rawNatLitC wb)as[nb|]eqn:hnb.
    + apply bind_ok in hr as[result[hfinish hr]];inversion hr;subst result post'.
      split;[exact hp'|exists(Nat.max fa fb)];unfold pureBinary;cbn[CoreReduction.checkerOps opWhnf].
      rewrite(normal_refines _ _(CoreFuelMonotonicity.all_slots fa(Nat.max fa fb)(Nat.le_max_l fa fb)mode)env d a wa hfa);cbn[bind ret].
      rewrite <-CachedGuards.raw_nat,hna.
      rewrite(normal_refines _ _(CoreFuelMonotonicity.all_slots fb(Nat.max fa fb)(Nat.le_max_r fa fb)mode)env d b wb hfb);cbn[bind ret].
      rewrite <-CachedGuards.raw_nat,hnb;exact hfinish.
    + inversion hr;subst;split;[exact hp'|exists(Nat.max fa fb)];unfold pureBinary;cbn[CoreReduction.checkerOps opWhnf].
      rewrite(normal_refines _ _(CoreFuelMonotonicity.all_slots fa(Nat.max fa fb)(Nat.le_max_l fa fb)mode)env d a wa hfa);cbn[bind ret].
      rewrite <-CachedGuards.raw_nat,hna.
      rewrite(normal_refines _ _(CoreFuelMonotonicity.all_slots fb(Nat.max fa fb)(Nat.le_max_r fa fb)mode)env d b wb hfb);cbn[bind ret].
      rewrite <-CachedGuards.raw_nat,hnb;reflexivity.
  - inversion hr;subst;split;[exact hp|exists fa];unfold pureBinary;cbn[CoreReduction.checkerOps opWhnf unaryCall]in *.
    rewrite hfa;cbn[bind ret];rewrite <-CachedGuards.raw_nat,hna;reflexivity.
Qed.
Theorem simulation:forall fe,(forall n,SourceIndex.find fe n=Env_find env n) ->
  forall s d e v out,CSOK mode env s ->Frame d e ->reduceNatI r fe d e s=ret(v,out) ->
  CSOK mode env out /\exists fuel,CoreNative.reduceNat(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env d e=ret v.
Proof.
  intros fe lookup s d e v out hs he hr.
  assert(hnat:CachedIndexedInference.natLitSupportedF fe=CoreLiterals.natLitSupported env)by exact(proj1(CachedIndexedInference.literals fe env lookup)).
  assert(hstored:forall c,natOpStoredF fe c=CoreNative.natOpStored env c)by(intro c;unfold natOpStoredF,CoreNative.natOpStored;rewrite lookup;reflexivity).
  unfold reduceNatI in hr;unfold CoreNative.reduceNat.
  destruct e;try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  apply SourceReduction.frame_app in he as[hf ha].
  destruct e1;try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  - destruct l;[|inversion hr;subst;split;[exact hs|exists 0;reflexivity]].
    rewrite hnat in hr;destruct(Name_eqb n natSuccName&&CoreLiterals.natLitSupported env).
    + exact(unary_simulation s d e2 v out hs ha hr).
    + inversion hr;subst;split;[exact hs|exists 0;reflexivity].
  - apply SourceReduction.frame_app in hf as[hhead harg].
    destruct e1_1;try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
    destruct l;[|inversion hr;subst;split;[exact hs|exists 0;reflexivity]].
    rewrite hstored,hnat in hr.
    destruct(Name_mem n CoreNative.binaryNames&&CoreNative.natOpStored env n).
    + exact(binary_simulation s d(fun na nb=>ret(CoreNative.natOpResult n na nb))e1_2 e2 v out hs harg ha hr).
    + destruct(Name_mem n CoreNative.natOpWfNames&&CoreLiterals.natLitSupported env).
      * exact(binary_simulation s d(fun _ _=>fail Unsupported NativeNatUnsupported)e1_2 e2 v out hs harg ha hr).
      * inversion hr;subst;split;[exact hs|exists 0;reflexivity].
Qed.
End Simulation.
End CachedNative.
Print Assumptions CachedNative.simulation.
