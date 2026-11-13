(** Each actual generated call row supplies exactly the dependent domain
    of the corresponding generated IH binder. Earlier IH binders do not
    change its interpretation. No flat recursive-slot presentation is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity BlockRecursor OpenTyping OpenSyntaxFacts FlatPosMono HoleMono FlatTeleAcc
  U4Slots CtorReturn FieldInvariants FlatFieldTelescope RecursiveHypothesis RecursiveSlotModel TelescopeFunctionReading
  OpenTelescopeReading GeneratedIHTypeReading GeneratedIHReading GeneratedIHDepth GeneratedPrefixReading
  GeneratedMinorReading GeneratedSlotList GeneratedCallData GeneratedCallRun.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedCallIHReading.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping OpenSyntaxFacts FlatPositivityMono.
Lemma data_nth:forall g rd c j fvs res ws l row,
  openPisAtFvars(ctorNumFields(GeneratedCallData.constructor g rd c j))
    (ctorDeclared(GeneratedCallData.constructor g rd c j))(length(genPrefix g))=Some(fvs,res)->
  targetPiDomsWith fvs(ctorWalked(GeneratedCallData.constructor g rd c j))=Some ws->
  nth_error(GeneratedSlotList.rows(GeneratedCallData.constructor g rd c j))l=Some row->
  nth_error(GeneratedCallData.data g rd c j)l=
    Some(GeneratedCallData.row g rd(GeneratedCallData.constructor g rd c j)fvs ws row).
Proof. intros;unfold GeneratedCallData.data;rewrite H,H0,nth_error_map,H1;reflexivity. Qed.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Definition domain(q:GeneratedCallData.Data)(motive:V)(rho:nat->V):V:=
  RecursiveHypothesis.piArgs C M H cval env phi rho(GeneratedCallData.domains q)
    (fun args=>SpineModel.apps motive
      (map(interp cval env phi(HoleMonotonicity.consList args rho))(GeneratedCallData.indices q)++
       [interp cval env phi(HoleMonotonicity.consList args rho)(GeneratedCallData.applied q)])).
Theorem read:forall g t tele w f d vs indices,
  ihParts g t tele w d=Some(vs,indices)->Scoped d w->Scoped d f->Scoped d(motVar g t)->
  forall rho r,
  interp cval env phi rho(readAt d(closeTelescope(map fvarTypeD vs)d
    (mkAppN(motVar g t)(indices++[mkAppN f vs]))))=
  domain(GeneratedCallData.mkData r(FlatTelescopeAccessibility.readFields d(map fvarTypeD vs))
    (map(readAt(d+length vs))indices)(readAt(d+length vs)(mkAppN f vs)))
    (interp cval env phi rho(readAt d(motVar g t)))rho.
Proof.
  intros g t tele w f d vs indices parts hw hf hm rho r.
  unfold ihParts in parts;destruct(openPisAtFvars tele w d)as[[xs leaf]|]eqn:opened;try discriminate.
  inversion parts;subst xs indices.
  destruct(OpenTelescopeReading.fields_scoped _ _ _ _ _ opened hw)as[len[fields leafScope]].
  pose proof(GeneratedIHTypeReading.body_scoped _ _ _ _ _ _ _
    (majorNumParams(nth t(genClasses g)defaultMajor))opened leafScope hm hf)as[bodyRange bodyClosed].
  assert(bound:fvarRange(mkAppN(motVar g t)
    (skipn(majorNumParams(nth t(genClasses g)defaultMajor))(getAppArgs leaf)++[mkAppN f vs]))<=d+length(map fvarTypeD vs)).
  { rewrite length_map,len;exact bodyRange. }
  rewrite(TelescopeFunctionReading.closePi_read C M H cval env phi _ _ _ fields bound).
  unfold domain;cbn[GeneratedCallData.domains GeneratedCallData.indices GeneratedCallData.applied].
  apply(RecursiveSlotModel.types_congr C M H cval env phi).
  intros args fit.
  pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ fit)as argsLength.
  rewrite ConstructorFieldInvariants.readFields_length,length_map in argsLength.
  rewrite length_map;unfold readAt;rewrite closeN_mkAppN,SpineModel.interp_apps,map_app;cbn[map];rewrite map_map.
  pose proof(GeneratedIHReading.old_read C M H cval env phi(motVar g t)d hm args rho)as motive.
  unfold readAt,ST in motive;rewrite argsLength in motive;rewrite motive,!map_app,!map_map;reflexivity.
Qed.
Theorem row:forall g rd x fvs ws l i t tele vs indices,
  nth_error(GeneratedSlotList.rows x)l=Some(i,(t,tele))->
  ihParts g t tele(nth i ws defaultExpr)(length(genPrefix g)+ctorNumFields x)=Some(vs,indices)->
  Scoped(length(genPrefix g)+ctorNumFields x)(nth i ws defaultExpr)->
  Scoped(length(genPrefix g)+ctorNumFields x)(nth i fvs defaultExpr)->
  Scoped(length(genPrefix g)+ctorNumFields x)(motVar g t)->
  exists ty,GeneratedMinorReading.ihType g x(length(genPrefix g))fvs ws l=Some ty /\
  forall rho prior,length prior=l->
  interp cval env phi(HoleMonotonicity.consList prior rho)
    (readAt(length(genPrefix g)+ctorNumFields x+l)ty)=
  domain(GeneratedCallData.row g rd x fvs ws(i,(t,tele)))
    (interp cval env phi rho(readAt(length(genPrefix g)+ctorNumFields x)(motVar g t)))rho.
Proof.
  intros g rd x fvs ws l i t tele vs indices selected parts hw hf hm.
  set(ty:=closeTelescope(map fvarTypeD vs)(length(genPrefix g)+ctorNumFields x)
    (mkAppN(motVar g t)(indices++[mkAppN(nth i fvs defaultExpr)vs]))).
  assert(base:GeneratedIHDepth.typ g t tele(nth i ws defaultExpr)(nth i fvs defaultExpr)
    (length(genPrefix g)+ctorNumFields x)=Some ty).
  { unfold GeneratedIHDepth.typ;rewrite parts;reflexivity. }
  exists ty;split.
  - unfold GeneratedMinorReading.ihType;rewrite(nth_error_nth _ _ (0,(0,0))selected).
    exact(GeneratedIHDepth.depth _ _ _ _ _ _ _ hw hf hm base l).
  - intros rho prior count;rewrite <-count.
    pose proof(GeneratedIHReading.old_read C M H cval env phi ty _
      (GeneratedIHDepth.scoped _ _ _ _ _ _ _ hw hf hm base)prior rho)as earlier.
    unfold ST in *;rewrite earlier.
    rewrite(GeneratedCallRun.row_read _ _ _ _ _ _ _ _ _ _ parts).
    exact(read _ _ _ _ _ _ _ _ parts hw hf hm rho(GeneratedCallData.recursor rd t)).
Qed.
Theorem prefix_row:forall g rd x fvs ws l i t tele vs indices s,
  nth_error(GeneratedSlotList.rows x)l=Some(i,(t,tele))->
  ihParts g t tele(nth i ws defaultExpr)(length(genPrefix g)+ctorNumFields x)=Some(vs,indices)->
  Scoped(length(genPrefix g)+ctorNumFields x)(nth i ws defaultExpr)->
  Scoped(length(genPrefix g)+ctorNumFields x)(nth i fvs defaultExpr)->
  motiveSlot(mkClassRead(genSlots g)[])t=Some s->genNumParams g+s<length(genPrefix g)->
  exists ty,GeneratedMinorReading.ihType g x(length(genPrefix g))fvs ws l=Some ty /\
  forall base prefix fields prior,length prefix=length(genPrefix g)->length fields=ctorNumFields x->length prior=l->
  interp cval env phi(HoleMonotonicity.consList prior(HoleMonotonicity.consList(prefix++fields)base))
    (readAt(length(genPrefix g)+ctorNumFields x+l)ty)=
  domain(GeneratedCallData.row g rd x fvs ws(i,(t,tele)))
    (nth(genNumParams g+s)prefix(P.pt C M))(HoleMonotonicity.consList(prefix++fields)base).
Proof.
  intros g rd x fvs ws l i t tele vs indices s selected parts hw hf slot bound.
  assert(motiveScope:Scoped(length(genPrefix g)+ctorNumFields x)(motVar g t)).
  { unfold motVar,slotVar;rewrite slot;split;cbn[fvarRange bvarBound];lia. }
  destruct(row g rd x fvs ws l i t tele vs indices selected parts hw hf motiveScope)as[ty[generated reading]].
  exists ty;split;[exact generated|];intros base prefix fields prior prefixLen fieldLen priorLen.
  rewrite(reading _ _ priorLen).
  pose proof(GeneratedPrefixReading.motive_value C M H cval env phi g t s slot prefix fields base ltac:(lia))as motive.
  rewrite prefixLen,fieldLen in motive;rewrite FlatFieldTelescope.consList_append in motive.
  unfold ST in *;rewrite motive;reflexivity.
Qed.
End Reading.
End GeneratedCallIHReading.
Print Assumptions GeneratedCallIHReading.prefix_row.
