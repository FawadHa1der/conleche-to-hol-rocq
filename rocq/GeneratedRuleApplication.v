(** Evaluate the actual generated RHS on its complete prefix and
    constructor fields. The generator's selected minor and exact IH list
    are preserved; their scope follows from checked retained paths. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity BlockRecursor OpenSyntaxFacts OpenTyping FlatPosMono HoleMono FlatTeleAcc U4Slots
  FlatBlockAccess RecursiveMinor GeneratedSlotList GeneratedRuleScopes GeneratedLambdaReading GeneratedIHReading
  GeneratedPrefixReading GeneratedRecursorTypeReading OpenTelescopeReading RestoredTelescopeSyntax RestoredTelescopeReading
  RecordedFieldReading BlockHoleFacts FlatFieldTelescope.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedRuleApplication.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono RestoredTelescopeSyntax RestoredTelescopeReading.
Lemma prefix_length:forall g pre,prefixBinders g=Some pre->length(genParams g)=genNumParams g->
  length pre=genNumParams g+length(genSlots g).
Proof.
  intros g pre hp hn;unfold prefixBinders in hp;destruct(optionMapM _ _)as[bs|]eqn:hb;try discriminate.
  injection hp as <-;rewrite length_app,length_map,hn.
  pose proof(proj1(BlockHoleFacts.optionMapM_nth _ _ _ _ _ hb))as hl;rewrite length_seq in hl;rewrite hl;reflexivity.
Qed.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem rule_read:forall g recOf rlvls c x rhs ctx ids d slots f,
  classGenRule g recOf rlvls c x=Some rhs->hasFvar rhs=false->
  prefixBinders g=Some(genPrefix g)->length(genParams g)=genNumParams g->
  (forall i e,nth_error(genParams g)i=Some e->exists ty,e=EFVar i ty)->
  ConstructorU4Slots.FieldsScoped 0(genPrefix g)->Scoped(length(genPrefix g))(ctorDeclared x)->
  Forall2(GeneratedSlotList.Matches ctx ids d)(GeneratedSlotList.rows x)slots->
  ConstructorU4Slots.FieldsScoped(hiAt ctx 0)(FlatBlockAccessibility.datumNormals d)->
  Scoped(hiAt ctx 0+length(FlatBlockAccessibility.datumNormals d))(FlatBlockAccessibility.datumResult d)->
  ClosedImages f->SafeImages(hiAt ctx 0)(length(genPrefix g))f->
  ctorNumFields x=length(FlatBlockAccessibility.datumNormals d)->
  ctorWalked x=replaceFVars f(closeTelescope(FlatBlockAccessibility.datumNormals d)(hiAt ctx 0)(FlatBlockAccessibility.datumResult d))->
  exists position ihmeta fvs res ws ihs,
    nth_error(genSlots g)position=Some(Minor c(cv_name(ctorVal x))ihmeta) /\
    openPisAtFvars(ctorNumFields x)(ctorDeclared x)(length(genPrefix g))=Some(fvs,res) /\
    targetPiDomsWith fvs(ctorWalked x)=Some ws /\
    optionFilterMapM(GeneratedLambdaReading.ihGenerate g recOf rlvls x fvs ws
      (GeneratedLambdaReading.prefixVars g(length(genPrefix g)))(length(genPrefix g)))(seq 0(ctorNumFields x))=Some ihs /\
    forall values xs rho,length values=length(genPrefix g)->length xs=ctorNumFields x->
    HoleMonotonicity.SpineFit cval env phi rho
      (FlatTelescopeAccessibility.readFields 0(genPrefix g++map fvarTypeD fvs))(values++xs)->
    SpineModel.apps(interp cval env phi rho rhs)(values++xs)=
      SpineModel.apps(nth(genNumParams g+position)values(P.pt C M))
        (xs++map(fun ih=>interp cval env phi(HoleMonotonicity.consList xs(HoleMonotonicity.consList values rho))
          (readAt(length(genPrefix g)+ctorNumFields x)ih))ihs).
Proof.
  intros g recOf rlvls c x rhs ctx ids d slots f hg hclosed hpre hparams hvars hprescope hdecl hmatches hfields hleaf hc hs hcount hwalk.
  destruct(GeneratedLambdaReading.generated_parts _ _ _ _ _ _ hg)as[res[fvs[ws[ihs[hopen[hws[hih[position[ihmeta[hposition he]]]]]]]]]].
  pose proof(proj1(openPisAtFvars_vars _ _ _ _ _ hopen))as hvlen.
  pose proof(openPisAtFvars_openers _ _ _ _ _ hopen)as hopeners.
  pose proof(GeneratedRuleScopes.ihs_scoped g recOf rlvls x(length(genPrefix g))fvs ws ctx ids d slots f ihs
    hmatches hfields hleaf hc hs ltac:(lia)hvlen hopeners hwalk hws hparams hvars hih)as hihscope.
  assert(hfieldsall:ConstructorU4Slots.FieldsScoped 0(genPrefix g++map fvarTypeD fvs)).
  { apply GeneratedRecursorTypeReading.scoped_append;[exact hprescope|].
    exact(proj1(proj2(OpenTelescopeReading.fields_scoped _ _ _ _ _ hopen hdecl))). }
  assert(hpos:genNumParams g+position<length(genPrefix g)).
  { pose proof(prefix_length g _ hpre hparams);assert(position<length(genSlots g))by(apply nth_error_Some;rewrite hposition;discriminate);lia. }
  assert(hbody:Scoped(length(genPrefix g)+ctorNumFields x)(mkAppN(slotVar g position)(fvs++ihs))).
  { apply RecordedFieldReading.apps_scope.
    - unfold slotVar;split;cbn[fvarRange bvarBound];lia.
    - apply Forall_app;split;[|exact hihscope].
      apply Forall_forall;intros v hv;apply In_nth_error in hv as[i hi].
      destruct(proj2(openPisAtFvars_vars _ _ _ _ _ hopen)i v hi)as[ty ->].
      assert(i<length fvs)by(apply nth_error_Some;rewrite hi;discriminate);split;cbn[fvarRange bvarBound];lia. }
  exists position,ihmeta,fvs,res,ws,ihs;split;[exact hposition|split;[exact hopen|split;[exact hws|split;[exact hih|]]]].
  intros values xs rho hvalues hxs hfit.
  pose proof(GeneratedLambdaReading.rule_app C M H cval env phi g position fvs ihs rhs he hclosed hfieldsall
    ltac:(rewrite length_app,length_map,hvlen;exact(proj1 hbody))rho(values++xs)hfit)as hr.
  cbn zeta in hr;rewrite length_app,length_map,hvlen in hr;
    rewrite <-(FlatFieldTelescope.consList_append V values xs rho)in hr.
  pose proof(GeneratedPrefixReading.slot_value C M H cval env phi g position values xs rho ltac:(lia))as hslot.
  rewrite hvalues,hxs in hslot;unfold ST in hslot;unfold ST in hr;rewrite hslot in hr.
  pose proof(GeneratedIHReading.openers_read C M H cval env phi _ _ _ _ _ hopen xs(HoleMonotonicity.consList values rho)hxs)as hfvs.
  unfold ST in hfvs;rewrite hfvs in hr;exact hr.
Qed.
End Reading.
End GeneratedRuleApplication.
Print Assumptions GeneratedRuleApplication.rule_read.
