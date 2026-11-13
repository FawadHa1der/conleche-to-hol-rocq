(** The actual generated recursive RHS lambda reads the same finite call
    row used by the graph. This statement handles arbitrary returned
    classes directly, without a flat recursive-slot presentation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity BlockRecursor OpenTyping OpenSyntaxFacts FlatPosMono HoleMono HoleFrame FlatTeleAcc
  U4Slots CtorReturn FieldInvariants FlatFieldTelescope RecursiveHypothesis RecursiveSlotModel TelescopeFunctionReading
  OpenTelescopeReading GeneratedIHTypeReading GeneratedIHReading GeneratedIHDepth GeneratedPrefixReading
  GeneratedMinorReading GeneratedSlotList GeneratedCallData GeneratedCallRun GeneratedLambdaReading.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedCallRuntime.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping OpenSyntaxFacts FlatPositivityMono.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Definition value(q:GeneratedCallData.Data)(recursive:V)(rho:nat->V):V:=
  MemberHoleFrames.holeFam C M H cval env phi rho(GeneratedCallData.domains q)
    (fun args=>SpineModel.apps recursive
      (map(interp cval env phi(HoleMonotonicity.consList args rho))(GeneratedCallData.indices q)++
       [interp cval env phi(HoleMonotonicity.consList args rho)(GeneratedCallData.applied q)])).
Theorem read:forall g t tele w f recursive d vs indices,
  ihParts g t tele w d=Some(vs,indices)->Scoped d w->Scoped d f->Scoped d recursive->
  forall rho r,
  interp cval env phi rho(readAt d(closeLams(map fvarTypeD vs)d
    (mkAppN recursive(indices++[mkAppN f vs]))))=
  value(GeneratedCallData.mkData r(FlatTelescopeAccessibility.readFields d(map fvarTypeD vs))
    (map(readAt(d+length vs))indices)(readAt(d+length vs)(mkAppN f vs)))
    (interp cval env phi rho(readAt d recursive))rho.
Proof.
  intros g t tele w f recursive d vs indices parts hw hf hm rho r.
  unfold ihParts in parts;destruct(openPisAtFvars tele w d)as[[xs leaf]|]eqn:opened;try discriminate.
  inversion parts;subst xs indices.
  destruct(OpenTelescopeReading.fields_scoped _ _ _ _ _ opened hw)as[len[fields leafScope]].
  pose proof(GeneratedIHTypeReading.body_scoped _ _ _ _ _ _ _
    (majorNumParams(nth t(genClasses g)defaultMajor))opened leafScope hm hf)as[bodyRange bodyClosed].
  assert(bound:fvarRange(mkAppN recursive
    (skipn(majorNumParams(nth t(genClasses g)defaultMajor))(getAppArgs leaf)++[mkAppN f vs]))<=d+length(map fvarTypeD vs)).
  { rewrite length_map,len;exact bodyRange. }
  rewrite(GeneratedLambdaReading.closeLams_read C M H cval env phi _ _ _ fields bound).
  unfold value;cbn[GeneratedCallData.domains GeneratedCallData.indices GeneratedCallData.applied].
  apply(RecursiveSlotModel.functions_congr C M H cval env phi).
  intros args fit.
  pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ fit)as argsLength.
  rewrite ConstructorFieldInvariants.readFields_length,length_map in argsLength.
  rewrite length_map;unfold readAt;rewrite closeN_mkAppN,SpineModel.interp_apps,map_app;cbn[map];rewrite map_map.
  pose proof(GeneratedIHReading.old_read C M H cval env phi recursive d hm args rho)as motive.
  unfold readAt,ST in motive;rewrite argsLength in motive;rewrite motive,!map_app,!map_map;reflexivity.
Qed.
Theorem row:forall g rd x fvs ws i t tele vs indices recOf levels pvars name,
  nth_error(ctorKinds x)i=Some(FieldRecursive t tele)->
  ihParts g t tele(nth i ws defaultExpr)(length(genPrefix g)+ctorNumFields x)=Some(vs,indices)->
  recOf t=Some name->
  Scoped(length(genPrefix g)+ctorNumFields x)(nth i ws defaultExpr)->
  Scoped(length(genPrefix g)+ctorNumFields x)(nth i fvs defaultExpr)->
  Scoped(length(genPrefix g)+ctorNumFields x)(mkAppN(EConst name levels)pvars)->
  exists ih,
    GeneratedLambdaReading.ihGenerate g recOf levels x fvs ws pvars(length(genPrefix g))i=Some(Some ih) /\
    forall rho,interp cval env phi rho(readAt(length(genPrefix g)+ctorNumFields x)ih)=
      value(GeneratedCallData.row g rd x fvs ws(i,(t,tele)))
        (interp cval env phi rho(readAt(length(genPrefix g)+ctorNumFields x)(mkAppN(EConst name levels)pvars)))rho.
Proof.
  intros g rd x fvs ws i t tele vs indices recOf levels pvars name kind parts called hw hf hr.
  eexists;split.
  - unfold GeneratedLambdaReading.ihGenerate;rewrite(nth_error_nth _ _ FieldOrdinary kind),parts,called;reflexivity.
  - intro rho;rewrite mkAppN_app.
    rewrite(GeneratedCallRun.row_read _ _ _ _ _ _ _ _ _ _ parts).
    exact(read g t tele(nth i ws defaultExpr)(nth i fvs defaultExpr)(mkAppN(EConst name levels)pvars)
      (length(genPrefix g)+ctorNumFields x)vs indices parts hw hf hr rho(GeneratedCallData.recursor rd t)).
Qed.
End Reading.
End GeneratedCallRuntime.
Print Assumptions GeneratedCallRuntime.row.
