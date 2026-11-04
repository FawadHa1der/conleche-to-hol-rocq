(** The source's filtered IH value list has exactly the retained recursive
    rows, in the same order. Pointwise row readings assemble into the
    graph-step hypothesis list without assuming a list-level equality. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor OpenTyping FlatPosMono
  RecursiveMinor GeneratedSlotList GeneratedLambdaReading GeneratedMinorScopes RecordedFieldReading.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedRuleValues.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping FlatPositivityMono.
Theorem rows:forall g recOf rlvls x fvs ws pvars dep indices ihs,
  optionFilterMapM(GeneratedLambdaReading.ihGenerate g recOf rlvls x fvs ws pvars dep)indices=Some ihs->
  Forall2(fun row ih=>GeneratedLambdaReading.ihGenerate g recOf rlvls x fvs ws pvars dep(fst row)=Some(Some ih))
    (filterMap(fun i=>match nth i(ctorKinds x)FieldOrdinary with
      FieldRecursive c tele=>Some(i,(c,tele))|FieldOrdinary=>None end)indices)ihs.
Proof.
  intros g recOf rlvls x fvs ws pvars dep indices;induction indices as[|i indices it];intros ihs hr;cbn[optionFilterMapM]in hr.
  - inversion hr;constructor.
  - destruct(GeneratedLambdaReading.ihGenerate g recOf rlvls x fvs ws pvars dep i)as[q|]eqn:hq;try discriminate.
    destruct(optionFilterMapM _ indices)as[rest|]eqn:hrest;try discriminate.
    cbn[filterMap];destruct(nth i(ctorKinds x)FieldOrdinary)as[|c tele]eqn:hk.
    + unfold GeneratedLambdaReading.ihGenerate in hq;rewrite hk in hq;inversion hq;subst q;inversion hr;subst ihs;exact(it rest eq_refl).
    + assert(exists ih,q=Some ih).
      { unfold GeneratedLambdaReading.ihGenerate in hq;rewrite hk in hq.
        destruct(ihParts _ _ _ _ _)as[[vs args]|];try discriminate;cbn[optionBind]in hq;
          destruct(recOf c);try discriminate;inversion hq;eauto. }
      destruct H as[ih ->];inversion hr;subst ihs;constructor;[exact hq|exact(it rest eq_refl)].
Qed.
Lemma aligned_maps:forall A B D E(P:A->B->Prop)(Q:A->D->Prop)(f:D->E)(h:B->E)xs ys zs,
  Forall2 P xs ys->Forall2 Q xs zs->
  (forall i a b d,nth_error xs i=Some a->nth_error ys i=Some b->P a b->Q a d->f d=h b)->
  map f zs=map h ys.
Proof.
  intros A B D E P Q f h xs ys zs hp;revert zs;induction hp as[|a b xs ys hab htail ih];intros zs hq he.
  - inversion hq;reflexivity.
  - inversion hq as[|? d ? ds had hrest];subst;cbn[map];f_equal.
    + exact(he 0 a b d eq_refl eq_refl hab had).
    + apply(ih ds hrest);intros i a' b' d' ha hb hpa hqa;exact(he(S i)a' b' d' ha hb hpa hqa).
Qed.
Theorem values:forall V(g:ClassGen)recOf rlvls x fvs ws pvars dep ctx ids d slots ihs
  (read:Expr->V)(value:RecursiveMinor.Slot->V),
  Forall2(GeneratedSlotList.Matches ctx ids d)(GeneratedSlotList.rows x)slots->
  optionFilterMapM(GeneratedLambdaReading.ihGenerate g recOf rlvls x fvs ws pvars dep)(seq 0(ctorNumFields x))=Some ihs->
  (forall l row s,nth_error(GeneratedSlotList.rows x)l=Some row->nth_error slots l=Some s->
    GeneratedSlotList.Matches ctx ids d row s->exists ih,
      GeneratedLambdaReading.ihGenerate g recOf rlvls x fvs ws pvars dep(RecursiveMinor.slotIndex s)=Some(Some ih) /\ read ih=value s)->
  map read ihs=map value slots.
Proof.
  intros V g recOf rlvls x fvs ws pvars dep ctx ids d slots ihs read value hs hg hr.
  apply(aligned_maps _ _ _ _ (GeneratedSlotList.Matches ctx ids d)
    (fun row ih=>GeneratedLambdaReading.ihGenerate g recOf rlvls x fvs ws pvars dep(fst row)=Some(Some ih))
    read value(GeneratedSlotList.rows x)slots ihs hs(rows _ _ _ _ _ _ _ _ _ _ hg)).
  intros l row s ih hl hslot hm hgen;destruct(hr l row s hl hslot hm)as[ih'[hgen' hv]].
  rewrite(proj1 hm)in hgen';rewrite hgen in hgen';inversion hgen';subst;exact hv.
Qed.
Theorem prefix_scoped:forall g dep r us,
  length(genParams g)=genNumParams g->
  (forall i e,nth_error(genParams g)i=Some e->exists ty,e=EFVar i ty)->
  Scoped dep(mkAppN(EConst r us)(GeneratedLambdaReading.prefixVars g dep)).
Proof.
  intros g dep r us hlen hparams;apply RecordedFieldReading.apps_scope;[split;cbn[fvarRange bvarBound];lia|].
  apply Forall_forall;intros e he;unfold GeneratedLambdaReading.prefixVars in he;apply in_map_iff in he as[i[<- hi]].
  apply in_seq in hi;destruct(i <? genNumParams g)eqn:hp.
  - apply Nat.ltb_lt in hp;destruct(hparams i(nth i(genParams g)defaultExpr)ltac:(apply nth_error_nth';lia))as[ty ->].
    split;cbn[fvarRange bvarBound];lia.
  - apply Nat.ltb_ge in hp;unfold slotVar;split;cbn[fvarRange bvarBound];lia.
Qed.
End GeneratedRuleValues.
Print Assumptions GeneratedRuleValues.values.
