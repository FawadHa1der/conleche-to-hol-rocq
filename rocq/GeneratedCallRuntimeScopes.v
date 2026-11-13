(** Every generated recursive RHS lambda is scoped using its actual
    ihParts run and opened field. No flat recursive-slot encoding is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor
  OpenSyntaxFacts OpenTyping FlatPosMono GeneratedLambdaReading GeneratedSlotList
  GeneratedRuleValues GeneratedRuleScopes GeneratedMinorScopes GeneratedIHTypeReading OpenTelescopeReading.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedCallRuntimeScopes.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping OpenSyntaxFacts FlatPositivityMono.
Theorem row:forall g recOf levels x fvs ws pvars dep i ih,
  Scoped(dep+ctorNumFields x)(nth i ws defaultExpr)->
  Scoped(dep+ctorNumFields x)(nth i fvs defaultExpr)->
  (forall name,Scoped(dep+ctorNumFields x)(mkAppN(EConst name levels)pvars))->
  GeneratedLambdaReading.ihGenerate g recOf levels x fvs ws pvars dep i=Some(Some ih)->
  Scoped(dep+ctorNumFields x)ih.
Proof.
  intros g recOf levels x fvs ws pvars dep i ih walked field prefixes generated.
  unfold GeneratedLambdaReading.ihGenerate in generated.
  destruct(nth i(ctorKinds x)FieldOrdinary)as[|target tele];[discriminate|].
  unfold ihParts in generated.
  destruct(openPisAtFvars tele(nth i ws defaultExpr)(dep+ctorNumFields x))as[[vs leaf]|]eqn:opened;try discriminate.
  cbn[optionBind fst snd]in generated;destruct(recOf target)as[name|]eqn:called;try discriminate.
  inversion generated;subst ih;rewrite mkAppN_app.
  destruct(OpenTelescopeReading.fields_scoped _ _ _ _ _ opened walked)as[count[fields leafScope]].
  apply GeneratedRuleScopes.closeLams_scope;[exact fields|].
  rewrite length_map,count.
  exact(GeneratedIHTypeReading.body_scoped _ _ _ _ _ _ _ _ opened leafScope(prefixes name)field).
Qed.
Theorem ihs:forall g recOf levels x fvs leaf ws pvars dep ihs,
  openPisAtFvars(ctorNumFields x)(ctorDeclared x)dep=Some(fvs,leaf)->
  (forall row,In row(GeneratedSlotList.rows x)->Scoped(dep+ctorNumFields x)(nth(fst row)ws defaultExpr))->
  (forall name,Scoped(dep+ctorNumFields x)(mkAppN(EConst name levels)pvars))->
  optionFilterMapM(GeneratedLambdaReading.ihGenerate g recOf levels x fvs ws pvars dep)(seq 0(ctorNumFields x))=Some ihs->
  Forall(Scoped(dep+ctorNumFields x))ihs.
Proof.
  intros g recOf levels x fvs leaf ws pvars dep ihs opened walked prefixes generated.
  pose proof(GeneratedRuleValues.rows _ _ _ _ _ _ _ _ _ _ generated)as aligned.
  pose proof(openPisAtFvars_vars _ _ _ _ _ opened)as[count variables].
  apply Forall_forall;intros ih inside;apply In_nth_error in inside as[l selected].
  destruct(GeneratedMinorScopes.forall2_nth _ _ _ _ _ aligned l ih selected)as[[i[target tele]][rowAt value]].
  apply(row g recOf levels x fvs ws pvars dep i ih);[exact(walked _ (nth_error_In _ _ rowAt))| |exact prefixes|exact value].
  destruct(GeneratedSlotList.rows_member _ _ _ _(nth_error_In _ _ rowAt))as[bounded kind].
  assert(fieldAt:nth_error fvs i=Some(nth i fvs defaultExpr))by(apply nth_error_nth';lia).
  destruct(variables i _ fieldAt)as[ty equal];rewrite equal;split;cbn[fvarRange bvarBound];lia.
Qed.
End GeneratedCallRuntimeScopes.
Print Assumptions GeneratedCallRuntimeScopes.ihs.
