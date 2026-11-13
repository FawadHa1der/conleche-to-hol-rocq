(** Application of the actual generated minor to its raw fields and actual
    call IHs. Each IH domain comes from GeneratedCallData.row; no flat
    recursive-slot representation is required. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity BlockRecursor OpenTyping OpenSyntaxFacts FlatPosMono HoleMono FlatTeleAcc
  U4Slots CtorReturn FieldInvariants FlatFieldTelescope SatisfiedSpine BlockHoleFacts
  GeneratedSlotList GeneratedIHReading GeneratedCallData GeneratedCallIHReading GeneratedMinorReading
  GeneratedMinorTypeReading GeneratedRecursorTypeReading.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedMinorApplication.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping OpenSyntaxFacts FlatPositivityMono.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Lemma fit_from_nth:forall fs values dep rho,
  length values=length fs->
  (forall j ty v,nth_error fs j=Some ty->nth_error values j=Some v->
    v ∈ˢ interp cval env phi(HoleMonotonicity.consList(firstn j values)rho)(readAt(dep+j)ty))->
  HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields dep fs)values.
Proof.
  induction fs as[|ty fs ih];intros[|v values]dep rho size typed;try discriminate;[exact I|].
  split.
  - pose proof(typed 0 ty v eq_refl eq_refl)as hv;rewrite Nat.add_0_r in hv;exact hv.
  - apply ih;[cbn[length]in size;lia|].
    intros j e x he hx;pose proof(typed(S j)e x he hx)as ht.
    cbn[firstn HoleMonotonicity.consList]in ht;replace(dep+S j)with(S dep+j)in ht by lia;exact ht.
Qed.
Theorem ihs_fit:forall g rd x fvs ws ihs rho values,
  optionMapM(GeneratedMinorReading.ihType g x(length(genPrefix g))fvs ws)
    (seq 0(length(GeneratedSlotList.rows x)))=Some ihs->
  length values=length(GeneratedSlotList.rows x)->
  (forall l i t tele,nth_error(GeneratedSlotList.rows x)l=Some(i,(t,tele))->
    exists vs indices,ihParts g t tele(nth i ws defaultExpr)(length(genPrefix g)+ctorNumFields x)=Some(vs,indices) /\
      Scoped(length(genPrefix g)+ctorNumFields x)(nth i ws defaultExpr) /\
      Scoped(length(genPrefix g)+ctorNumFields x)(nth i fvs defaultExpr) /\
      Scoped(length(genPrefix g)+ctorNumFields x)(motVar g t))->
  (forall l i t tele v,nth_error(GeneratedSlotList.rows x)l=Some(i,(t,tele))->nth_error values l=Some v->
    v ∈ˢ GeneratedCallIHReading.domain C M H cval env phi
      (GeneratedCallData.row g rd x fvs ws(i,(t,tele)))
      (interp cval env phi rho(readAt(length(genPrefix g)+ctorNumFields x)(motVar g t)))rho)->
  HoleMonotonicity.SpineFit cval env phi rho
    (FlatTelescopeAccessibility.readFields(length(genPrefix g)+ctorNumFields x)ihs)values.
Proof.
  intros g rd x fvs ws ihs rho values generated size rows typed.
  destruct(BlockHoleFacts.optionMapM_nth _ _ _ _ _ generated)as[ihsLength ihsAt];rewrite length_seq in ihsLength.
  apply fit_from_nth;[lia|];intros l ty v hty hv.
  assert(bound:l<length(GeneratedSlotList.rows x)).
  { assert(l<length ihs)by(apply nth_error_Some;rewrite hty;discriminate);lia. }
  destruct(nth_error(GeneratedSlotList.rows x)l)as[[i[t tele]]|]eqn:selected.
  2:{ apply nth_error_None in selected;lia. }
  destruct(rows l i t tele selected)as[vs[indices[parts[hw[hf hm]]]]].
  destruct(GeneratedCallIHReading.row C M H cval env phi g rd x fvs ws l i t tele vs indices selected parts hw hf hm)
    as[ty'[actual reading]].
  assert(seqAt:nth_error(seq 0(length(GeneratedSlotList.rows x)))l=Some l).
  { rewrite nth_error_seq;assert(ltb:(l <? length(GeneratedSlotList.rows x))=true)by(apply Nat.ltb_lt;exact bound);rewrite ltb;reflexivity. }
  destruct(ihsAt l l seqAt)as[e[he run]];rewrite hty in he;inversion he;subst e.
  rewrite actual in run;inversion run;subst ty'.
  assert(prior:length(firstn l values)=l)by(rewrite firstn_length;lia).
  unfold ST in *;rewrite(reading rho(firstn l values)prior);exact(typed l i t tele v selected hv).
Qed.
Theorem applied:forall g rd c x ty fvs res ws ihs,
  minorTy g c x(length(genPrefix g))=Some ty->
  openPisAtFvars(ctorNumFields x)(ctorDeclared x)(length(genPrefix g))=Some(fvs,res)->
  targetPiDomsWith fvs(ctorWalked x)=Some ws->
  optionMapM(GeneratedMinorReading.ihType g x(length(genPrefix g))fvs ws)
    (seq 0(length(GeneratedSlotList.rows x)))=Some ihs->
  ConstructorU4Slots.FieldsScoped(length(genPrefix g))(map fvarTypeD fvs++ihs)->
  Scoped(length(genPrefix g)+ctorNumFields x)(GeneratedMinorReading.conclusion g c x fvs res)->
  (forall l i t tele,nth_error(GeneratedSlotList.rows x)l=Some(i,(t,tele))->
    exists vs indices,ihParts g t tele(nth i ws defaultExpr)(length(genPrefix g)+ctorNumFields x)=Some(vs,indices) /\
      Scoped(length(genPrefix g)+ctorNumFields x)(nth i ws defaultExpr) /\
      Scoped(length(genPrefix g)+ctorNumFields x)(nth i fvs defaultExpr) /\
      Scoped(length(genPrefix g)+ctorNumFields x)(motVar g t))->
  forall rho minor fields values,
  minor ∈ˢ interp cval env phi rho(readAt(length(genPrefix g))ty)->
  HoleMonotonicity.SpineFit cval env phi rho
    (FlatTelescopeAccessibility.readFields(length(genPrefix g))(map fvarTypeD fvs))fields->
  length values=length(GeneratedSlotList.rows x)->
  (forall l i t tele v,nth_error(GeneratedSlotList.rows x)l=Some(i,(t,tele))->nth_error values l=Some v->
    v ∈ˢ GeneratedCallIHReading.domain C M H cval env phi
      (GeneratedCallData.row g rd x fvs ws(i,(t,tele)))
      (interp cval env phi(HoleMonotonicity.consList fields rho)
        (readAt(length(genPrefix g)+ctorNumFields x)(motVar g t)))(HoleMonotonicity.consList fields rho))->
  SpineModel.apps minor(fields++values) ∈ˢ interp cval env phi(HoleMonotonicity.consList fields rho)
    (readAt(length(genPrefix g)+ctorNumFields x)(GeneratedMinorReading.conclusion g c x fvs res)).
Proof.
  intros g rd c x ty fvs res ws ihs minorRun opened restored generated scope conclusion rows rho minor fields values
    member fitted size typed.
  pose proof(proj1(openPisAtFvars_vars _ _ _ _ _ opened))as fieldsLength.
  pose proof(ihs_fit g rd x fvs ws ihs(HoleMonotonicity.consList fields rho)values generated size rows typed)as ihfit.
  assert(allfit:HoleMonotonicity.SpineFit cval env phi rho
    (FlatTelescopeAccessibility.readFields(length(genPrefix g))(map fvarTypeD fvs++ihs))(fields++values)).
  { rewrite GeneratedRecursorTypeReading.fields_append,length_map,fieldsLength.
    exact(SatisfiedSpine.append cval env phi _ _ _ fitted _ _ ihfit). }
  rewrite(GeneratedMinorTypeReading.parts_exact _ _ _ _ _ _ _ _ _ minorRun opened restored generated)in member.
  assert(bodyBound:fvarRange(GeneratedMinorReading.conclusion g c x fvs res)<=
    length(genPrefix g)+length(map fvarTypeD fvs++ihs)).
  { rewrite length_app,length_map,fieldsLength;destruct conclusion;lia. }
  pose proof(GeneratedMinorReading.telescope_apply C M H cval env phi _ _ _ scope bodyBound rho minor member _ allfit)as applied.
  rewrite length_app,length_map,fieldsLength in applied.
  pose proof(proj1(BlockHoleFacts.optionMapM_nth _ _ _ _ _ generated))as ihLength;rewrite length_seq in ihLength.
  rewrite <-FlatFieldTelescope.consList_append in applied.
  replace(length(genPrefix g)+(ctorNumFields x+length ihs))with(length(genPrefix g)+ctorNumFields x+length values)in applied by lia.
  pose proof(GeneratedIHReading.old_read C M H cval env phi(GeneratedMinorReading.conclusion g c x fvs res)_ conclusion values
    (HoleMonotonicity.consList fields rho))as old.
  unfold ST in *;rewrite old in applied;exact applied.
Qed.
End Reading.
End GeneratedMinorApplication.
Print Assumptions GeneratedMinorApplication.applied.
