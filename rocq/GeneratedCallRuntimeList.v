(** The source generator's complete ordered IH value list reads the same
    GeneratedCallData rows. The recursive name is selected by the actual
    first-match classRecOf computation, including repeated class entries. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping OpenSyntaxFacts FlatPosMono
  GeneratedLambdaReading GeneratedRuleValues GeneratedSlotList GeneratedCallRun GeneratedCallData
  GeneratedCallRuntime GeneratedCalleeSelection.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedCallRuntimeList.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping OpenSyntaxFacts FlatPositivityMono.
Lemma maps:forall A B D(P:A->B->Prop)(xs:list A)(ys:list B)(f:A->D)(h:B->D),
  Forall2 P xs ys->(forall x y,In x xs->P x y->h y=f x)->map h ys=map f xs.
Proof.
  intros A B D P xs ys f h aligned;induction aligned;intro equal;[reflexivity|cbn[map];f_equal].
  - apply equal;[left;reflexivity|exact H].
  - apply IHaligned;intros a b inside related;apply equal;[right;exact inside|exact related].
Qed.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem values:forall g rd gens c j levels fvs res ws ihs,
  length gens=length(readClasses rd)->
  openPisAtFvars(ctorNumFields(GeneratedCallData.constructor g rd c j))
    (ctorDeclared(GeneratedCallData.constructor g rd c j))(length(genPrefix g))=Some(fvs,res)->
  targetPiDomsWith fvs(ctorWalked(GeneratedCallData.constructor g rd c j))=Some ws->
  length(genParams g)=genNumParams g->
  (forall i e,nth_error(genParams g)i=Some e->exists ty,e=EFVar i ty)->
  (forall row,In row(GeneratedSlotList.rows(GeneratedCallData.constructor g rd c j))->
    Scoped(length(genPrefix g)+ctorNumFields(GeneratedCallData.constructor g rd c j))(nth(fst row)ws defaultExpr))->
  optionFilterMapM(GeneratedLambdaReading.ihGenerate g(classRecOf(readClasses rd)gens)levels
    (GeneratedCallData.constructor g rd c j)fvs ws(GeneratedLambdaReading.prefixVars g(length(genPrefix g)))(length(genPrefix g)))
    (seq 0(ctorNumFields(GeneratedCallData.constructor g rd c j)))=Some ihs->
  forall rho,
  let depth:=length(genPrefix g)+ctorNumFields(GeneratedCallData.constructor g rd c j)in
  map(fun ih=>interp cval env phi rho(readAt depth ih))ihs=
    map(fun q=>GeneratedCallRuntime.value C M H cval env phi q
      (interp cval env phi rho(readAt depth(mkAppN
        (EConst(cv_name(nth(GeneratedCallData.callee q)gens InductiveBlocks.defaultCV))levels)
        (GeneratedLambdaReading.prefixVars g(length(genPrefix g))))))rho)(GeneratedCallData.data g rd c j).
Proof.
  intros g rd gens c j levels fvs res ws ihs size opened restored params variables walked generated rho depth.
  pose proof(GeneratedRuleValues.rows _ _ _ _ _ _ _ _ _ _ generated)as aligned.
  unfold GeneratedCallData.data;rewrite opened,restored,map_map.
  apply(maps _ _ _ _ _ _ _ _ aligned).
  intros[i[target tele]]ih inside valueRun.
  destruct(GeneratedSlotList.rows_member _ _ _ _ inside)as[bounded kind].
  pose proof valueRun as generatedRow;unfold GeneratedLambdaReading.ihGenerate in generatedRow;cbn[fst]in generatedRow.
  rewrite(nth_error_nth _ _ FieldOrdinary kind)in generatedRow.
  destruct(ihParts g target tele(nth i ws defaultExpr)depth)as[[vs indices]|]eqn:parts.
  2:{ change(ihParts g target tele(nth i ws defaultExpr)(length(genPrefix g)+ctorNumFields(GeneratedCallData.constructor g rd c j))=None)in parts;
      rewrite parts in generatedRow;discriminate. }
  change(ihParts g target tele(nth i ws defaultExpr)(length(genPrefix g)+ctorNumFields(GeneratedCallData.constructor g rd c j))=Some(vs,indices))in parts.
  rewrite parts in generatedRow;cbn[optionBind]in generatedRow.
  destruct(classRecOf(readClasses rd)gens target)as[name|]eqn:called;try discriminate.
  assert(field:Scoped depth(nth i fvs defaultExpr)).
  { pose proof(openPisAtFvars_vars _ _ _ _ _ opened)as[count vars].
    assert(fieldAt:nth_error fvs i=Some(nth i fvs defaultExpr))by(apply nth_error_nth';lia).
    destruct(vars i _ fieldAt)as[ty equal];rewrite equal;unfold depth;split;cbn[fvarRange bvarBound];lia. }
  assert(prefix:Scoped depth(mkAppN(EConst name levels)(GeneratedLambdaReading.prefixVars g(length(genPrefix g))))).
  { destruct(GeneratedRuleValues.prefix_scoped g(length(genPrefix g))name levels params variables);unfold depth;split;lia. }
  destruct(GeneratedCallRuntime.row C M H cval env phi g rd(GeneratedCallData.constructor g rd c j)fvs ws i target tele vs indices
    (classRecOf(readClasses rd)gens)levels(GeneratedLambdaReading.prefixVars g(length(genPrefix g)))name kind parts called
    (walked _ inside)field prefix)as[ih'[generated' reading]].
  change(GeneratedLambdaReading.ihGenerate g(classRecOf(readClasses rd)gens)levels(GeneratedCallData.constructor g rd c j)fvs ws
    (GeneratedLambdaReading.prefixVars g(length(genPrefix g)))(length(genPrefix g))i=Some(Some ih))in valueRun.
  rewrite valueRun in generated';inversion generated';subst ih'.
  etransitivity;[exact(reading rho)|].
  pose proof(proj2(proj2(GeneratedCalleeSelection.actual rd gens target name size called)))as selected.
  rewrite selected;reflexivity.
Qed.
End Reading.
End GeneratedCallRuntimeList.
Print Assumptions GeneratedCallRuntimeList.values.
