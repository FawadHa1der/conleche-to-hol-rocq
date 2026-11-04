(** Raw U4 and uniform-bound invariants for actual source field walks.
    Only normalization's proved frame preservation is used here; no
    semantic statement about arbitrary erased type readings is assumed. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping FlatPosDeriv FlatPosMono FlatPosAcc HoleMono HoleAcc TeleAcc BoundInvariant FieldWalkFacts
  FlatTeleAcc U4Slots FieldInvariants SourceFrame ParameterContextBridge FlatFieldGaps SourceFramedReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFieldInvariants.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivity FlatPositivityMono ConstructorFieldWalk ConstructorFieldInvariants.
Module HM:=HoleMonotonicity.
Module BI:=PositivityBoundInvariant.
Module FA:=FlatPositivityAcc.
Module FT:=FlatTelescopeAccessibility.
Module TA:=TelescopeAccessibility.
Module FG:=FlatFieldGaps.
Module SR:=SourceFramedReading.
Module U4S:=ConstructorU4Slots.
Lemma frames_scoped:forall fs dep,FG.Frames dep fs->U4S.FieldsScoped dep fs.
Proof. induction fs;intros dep hf;[exact I|split;[apply SR.scope;exact(proj1 hf)|apply IHfs;exact(proj2 hf)]]. Qed.
Lemma frames_nth:forall fs dep j e,FG.Frames dep fs->nth_error fs j=Some e->SourceFrame.Frame(dep+j)e.
Proof.
  induction fs;intros dep[|j]e hf he;try discriminate.
  - inversion he;subst;rewrite Nat.add_0_r;exact(proj1 hf).
  - replace(dep+S j)with(S dep+j)by lia;exact(IHfs(S dep)j e(proj2 hf)he).
Qed.
Section Shapes.
Variables(ops:CheckerOps)(env:Env).
Hypothesis normal_frame:forall d e nf,SourceFrame.Frame d e->opWhnf ops env d e=ret nf->SourceFrame.Frame d nf.
Theorem fields_frames:forall ctx prog n dep e kinds ads nds rest,FieldsD ops env ctx prog n dep e kinds ads nds rest->
  SourceFrame.Frame dep e->FG.Frames dep ads /\FG.Frames dep nds /\SourceFrame.Frame(dep+n)rest.
Proof.
  intros ctx prog n dep e kinds ads nds rest hd;induction hd;intro hf.
  - rewrite Nat.add_0_r;split;[exact I|split;[exact I|exact hf]].
  - destruct(ParameterContextBridge.frame_pi_parts _ _ _ hf)as[hA[hwB[hbB hlB]]].
    destruct(IHhd(SourceFrame.frame_open dep a b hA hwB hbB hlB))as[hads[hnds hrest]].
    split;[split;assumption|split;[split;[exact(FG.flat_frame ops env ctx prog normal_frame _ _ _ _ _ H hA)|exact hnds]|]].
    replace(dep+S n)with(S dep+n)by lia;exact hrest.
Qed.
Theorem fields_scoped:forall ctx prog n dep e kinds ads nds rest,FieldsD ops env ctx prog n dep e kinds ads nds rest->
  SourceFrame.Frame dep e->U4S.FieldsScoped dep ads /\U4S.FieldsScoped dep nds /\Scoped(dep+n)rest.
Proof.
  intros;destruct(fields_frames _ _ _ _ _ _ _ _ _ H H0)as[ha[hn hr]];split;[apply frames_scoped;exact ha|split;[apply frames_scoped;exact hn|apply SR.scope;exact hr]].
Qed.
Theorem flat_boundNoBVar:forall ctx prog d kb e kind nf,FlatD ops env ctx prog d kb e kind nf->SourceFrame.Frame d e->
  BI.BoundNoBVar(HM.closedHoles d(ctxNumParams ctx)(hiAt ctx(length prog)))(readAt d nf).
Proof.
  intros ctx prog d kb e kind nf hd;induction hd;intro hs.
  - apply BI.boundNoBVar_of_noBVar;destruct(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e)eqn:ho.
    + destruct(SR.scope _ _(normal_frame _ _ _ hs H))as[hf hb];apply HM.readAt_noBVar with(names:=ctxNames ctx);assumption.
    + destruct(SR.scope _ _ hs)as[hf hb];apply HM.readAt_noBVar with(names:=ctxNames ctx);assumption.
  - pose proof(normal_frame _ _ _ hs H)as hpi;pose proof(SR.scope _ _ hpi)as hscope.
    destruct(ParameterContextBridge.frame_pi_parts _ _ _ hpi)as[hA[hwB[hbB hlB]]].
    pose proof(SourceFrame.frame_open dep a b hA hwB hbB hlB)as hopen.
    pose proof(SR.scope _ _(FG.flat_frame ops env ctx prog normal_frame _ _ _ _ _ hd hopen))as hnfs.
    specialize(IHhd hopen);unfold readAt;cbn[closeN BI.BoundNoBVar];split.
    + apply HM.readAt_noBVar with(names:=ctxNames ctx);[destruct hscope;simpl in *;lia|destruct hscope;simpl in *;lia|exact H1].
    + rewrite(closeN_abstract1 nf dep 0(proj1 hnfs));eapply BI.boundNoBVar_mono;[|exact IHhd].
      intros[|i]hi;[contradiction|unfold HM.closedHoles,HM.shiftHole in *;simpl in *;lia].
  - rewrite readAt_appFn,H1;simpl;apply BI.boundNoBVar_apps;discriminate.
Qed.
End Shapes.
Section Bound.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ops:CheckerOps).
Hypothesis normal_frame:forall d e nf,SourceFrame.Frame d e->opWhnf ops env d e=ret nf->SourceFrame.Frame d nf.
Theorem bound_agree:forall ctx n e kinds ads nds rest,FieldsD ops env ctx [] n(hiAt ctx 0)e kinds ads nds rest->
  SourceFrame.Frame(hiAt ctx 0)e->U4 kinds n(closeTelescope nds(hiAt ctx 0)rest)->forall w l rho rho',
  TA.TAgr(length(ctxNames ctx))(ordOf kinds)l rho rho'->
  FT.walkBounds C M H cval env phi w(hiAt ctx 0)nds l rho=FT.walkBounds C M H cval env phi w(hiAt ctx 0)nds l rho'.
Proof.
  intros ctx n e kinds ads nds rest hd hs hu w l rho rho' hr;destruct(Nat.lt_ge_cases l(length nds))as[hl|hl].
  - destruct(nth_error nds l)as[nd|]eqn:hnd;[|apply nth_error_None in hnd;lia].
    destruct(fieldsD_lengths ops env ctx [] _ _ _ _ _ _ _ hd)as[hks[has hns]].
    destruct(fields_scoped ops env normal_frame ctx [] _ _ _ _ _ _ _ hd hs)as[hads[hnds hrest]].
    destruct(nth_error ads l)as[a|]eqn:had;[|apply nth_error_None in had;lia].
    destruct(fieldsD_indexed ops env ctx [] _ _ _ _ _ _ _ hd l a had)as[kind[nf[hk[hn hdfield]]]].
    rewrite hnd in hn;inversion hn;subst nf;rewrite !walkBounds_nth with(nd:=nd)by exact hnd.
    apply(BI.fieldBound_invariant C M H cval env phi _ (fun i=>HM.closedHoles(hiAt ctx 0+l)(ctxNumParams ctx)(hiAt ctx 0)i\/Ignored kinds l i)).
    + apply BI.boundNoBVar_or.
      * exact(flat_boundNoBVar ops env normal_frame ctx [] _ _ _ _ _ hdfield
          (frames_nth ads(hiAt ctx 0)l a(proj1(fields_frames ops env normal_frame ctx [] _ _ _ _ _ _ _ hd hs))had)).
      * apply BI.boundNoBVar_of_noBVar;eapply u4_ignored;[exact hnds|rewrite hns;exact(proj1 hrest)|exact hns|exact hu|exact hnd].
    + unfold hiAt;simpl;rewrite !Nat.add_0_r;apply tagr_agrees;exact hr.
  - rewrite !walkBounds_out by exact hl;reflexivity.
Qed.
Theorem ordinary_agree:forall ctx n e kinds ads nds rest,FieldsD ops env ctx [] n(hiAt ctx 0)e kinds ads nds rest->
  SourceFrame.Frame(hiAt ctx 0)e->U4 kinds n(closeTelescope nds(hiAt ctx 0)rest)->
  TA.OrdinaryReadings C M H cval env phi(length(ctxNames ctx))(ordOf kinds)0(FT.readFields(hiAt ctx 0)nds).
Proof.
  intros ctx n e kinds ads nds rest hd hs hu l f hf ho rho rho' hr;simpl in ho,hr.
  destruct(fieldsD_lengths ops env ctx [] _ _ _ _ _ _ _ hd)as[hks[has hns]].
  destruct(fields_scoped ops env normal_frame ctx [] _ _ _ _ _ _ _ hd hs)as[hads[hnds hrest]].
  assert(hl:l<length nds)by(rewrite <-(readFields_length nds(hiAt ctx 0));apply nth_error_Some;rewrite hf;discriminate).
  destruct(nth_error nds l)as[nd|]eqn:hnd;[|apply nth_error_None in hnd;lia].
  pose proof(readFields_nth nds(hiAt ctx 0)l nd hnd)as he;rewrite hf in he;inversion he;subst f.
  destruct(nth_error ads l)as[a|]eqn:had;[|apply nth_error_None in had;lia].
  destruct(fieldsD_indexed ops env ctx [] _ _ _ _ _ _ _ hd l a had)as[kind[nf[hk[hn hdfield]]]].
  rewrite hnd in hn;inversion hn;subst nf.
  assert(hkind:kindOrdinary kind=true)by(unfold ordOf in ho;rewrite(nth_error_nth kinds l Ordinary hk)in ho;exact ho).
  apply(HM.interp_noBVar cval env phi _ (fun i=>HM.closedHoles(hiAt ctx 0+l)(ctxNumParams ctx)(hiAt ctx 0)i\/Ignored kinds l i)).
  - apply BI.noBVar_or.
    + apply HM.readAt_noBVar with(names:=ctxNames ctx);[exact(proj1(fieldsScoped_nth nds(hiAt ctx 0)l nd hnds hnd))|exact(proj2(fieldsScoped_nth nds(hiAt ctx 0)l nd hnds hnd))|].
      exact(flatD_ordinary_noocc ops env ctx [] _ _ _ _ _ hdfield hkind).
    + eapply u4_ignored;[exact hnds|rewrite hns;exact(proj1 hrest)|exact hns|exact hu|exact hnd].
  - unfold hiAt;simpl;rewrite !Nat.add_0_r;apply tagr_agrees;exact hr.
Qed.
End Bound.
End SourceFieldInvariants.
Print Assumptions SourceFieldInvariants.bound_agree.
Print Assumptions SourceFieldInvariants.ordinary_agree.
