(** Curry generated lambdas in a later environment while retaining the
    original checked domain interpretation. Only resolved domain readings
    move through genuine environment growth; endpoint expressions may use
    newly installed recursor names. Checker callbacks are never replayed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import ReadNameSupport Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity BlockRecursor OpenTyping HoleMono HoleFrame FlatTeleAcc U4Slots
  GeneratedLambdaReading RestoredTelescopeReading GeneratedMinorResolution EnvironmentGrowth GrowingReading.
Import ListNotations.
Unset Implicit Arguments.
Module GrowingTelescopeFunction.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping RestoredTelescopeReading.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval cval':Name->(Name->nat)->V)(env env':Env)(phi:Name->nat).
Hypothesis growth:EnvironmentGrowth.Grows env cval env' cval'.
Theorem functions_congr:forall fs ws ds dt source target,
  DomainsRead cval env phi ds dt source target fs ws->Forall(GeneratedMinorResolution.Resolves env)ws->forall g h,
  (forall xs,HoleMonotonicity.SpineFit cval env phi source(FlatTelescopeAccessibility.readFields ds fs)xs->h xs=g xs)->
  MemberHoleFrames.holeFam C M H cval' env' phi target(FlatTelescopeAccessibility.readFields dt ws)h=
  MemberHoleFrames.holeFam C M H cval env phi source(FlatTelescopeAccessibility.readFields ds fs)g.
Proof.
  induction fs as[|a fs ih];intros[|b ws]ds dt source target hr hs g h he;try contradiction.
  - exact(he[]I).
  - destruct hr as[hd hr];inversion hs as[|? ? hb hws];subst;cbn[FlatTelescopeAccessibility.readFields MemberHoleFrames.holeFam].
    rewrite(ReadNameSupport.reading cval cval' env env'(GrowingReading.lookup _ _ _ _ growth)(GrowingReading.values _ _ _ _ growth)(readAt dt b)
      (GeneratedMinorResolution.read_resolves env b dt hb)phi target).
    unfold ST in hd;rewrite hd;apply lamV_congr;intros x hx;
      apply(ih ws(S ds)(S dt)(push x source)(push x target)(hr x)hws).
    intros xs hxs;apply(he(x::xs));split;assumption.
Qed.
Theorem lambda_transfer:forall fs ws ds dt source target body value,
  DomainsRead cval env phi ds dt source target fs ws->Forall(GeneratedMinorResolution.Resolves env)ws->
  ConstructorU4Slots.FieldsScoped dt ws->fvarRange body<=dt+length ws->
  (forall xs,HoleMonotonicity.SpineFit cval env phi source(FlatTelescopeAccessibility.readFields ds fs)xs->
    interp cval' env' phi(HoleMonotonicity.consList xs target)(readAt(dt+length ws)body)=value xs)->
  interp cval' env' phi target(readAt dt(closeLams ws dt body))=
  MemberHoleFrames.holeFam C M H cval env phi source(FlatTelescopeAccessibility.readFields ds fs)value.
Proof.
  intros fs ws ds dt source target body value hr hs hscope hb he;unfold ST;
    rewrite GeneratedLambdaReading.closeLams_read by assumption;
    apply(functions_congr fs ws ds dt source target hr hs);exact he.
Qed.
End Reading.
End GrowingTelescopeFunction.
Print Assumptions GrowingTelescopeFunction.lambda_transfer.
