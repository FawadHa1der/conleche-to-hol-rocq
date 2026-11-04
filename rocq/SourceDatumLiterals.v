(** The accepted absolute-field checks and original crest inference supply
    every literal guard in the retained field and result-index expressions.
    The result is syntactic and does not assume an inhabited telescope. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosMono
  FieldWalkFacts FieldInvariants FlatTeleAcc U4Slots FlatBlockAccess CtorDataExtraction AbsoluteFieldChecks
  SourceFrame SourceFramedReading SourceFieldInvariants NormalSourceFrames SourceRetainedBounds SourceLiteralInputs.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDatumLiterals.
Import BlockInstallation BlockPositivity OpenTyping ConstructorFieldWalk.
Module LI:=SourceLiteralInputs.
Module FB:=FlatBlockAccessibility.
Module FT:=FlatTelescopeAccessibility.
Lemma fields_rest:forall ops env ctx prog n dep e kinds ads nds rest,
  FieldsD ops env ctx prog n dep e kinds ads nds rest->LI.guarded env e=true->LI.guarded env rest=true.
Proof.
  intros ops env ctx prog n dep e kinds ads nds rest hd;induction hd;intro hg;[exact hg|].
  unfold LI.guarded in hg;cbn[LI.scan]in hg;apply andb_true_iff in hg as[ha hb].
  apply IHhd;apply LI.instantiate;[exact hb|reflexivity].
Qed.
Lemma read_fields:forall env fs dep,(forall e,In e fs->LI.guarded env e=true)->
  forall e,In e(FT.readFields dep fs)->LI.guarded env e=true.
Proof.
  intros env fs;induction fs;intros dep hg e he;[contradiction|].
  cbn[FT.readFields]in he;destruct he as[<-|he].
  - unfold LI.guarded,readAt;rewrite LI.close;apply hg;left;reflexivity.
  - apply(IHfs(S dep));[intros z hz;apply hg;right;exact hz|exact he].
Qed.
Section Checked.
Variables(ops:CheckerOps)(env:Env).
Hypothesis infer_inputs:forall dep e ty,opInfer ops env dep e=ret ty->LI.guarded env e=true.
Hypothesis normal_frames:forall dep e nf,opWhnf ops env dep e=ret nf->SourceFrame.Frame dep e->
  SourceFrame.Frame dep nf /\SourceFrame.LeavesSub nf e.
Lemma normal_frame:forall dep e nf,SourceFrame.Frame dep e->opWhnf ops env dep e=ret nf->SourceFrame.Frame dep nf.
Proof. intros dep e nf hf hr;exact(proj1(normal_frames dep e nf hr hf)). Qed.
Theorem field_checks:forall isProp large s dep fvs idxArgs n sorts,
  checkStructFieldSortsI ops env isProp large s dep fvs idxArgs n=ret sorts->forall j fv,
  j<n->nth_error fvs j=Some fv->LI.guarded env(fvarTypeD fv)=true.
Proof.
  intros isProp large s dep fvs idxArgs n;induction n;intros sorts hr j fv hj hf;[lia|].
  cbn[checkStructFieldSortsI]in hr;apply bind_ok in hr as[v[hv hr]];apply bind_ok in hr as[ty[ht hr]];
    apply bind_ok in hr as[u[hu hr]];apply bind_ok in hr as[[][hg hr]];apply bind_ok in hr as[us[hs hr]].
  destruct(Nat.eq_dec j n)as[->|hne].
  - apply unwrap_ok in hv;rewrite hf in hv;inversion hv;subst v;exact(infer_inputs _ _ _ ht).
  - exact(IHn us hs j fv ltac:(lia)hf).
Qed.
Theorem datum:forall ctx holes cs os j cv nf out d,
  ConstructorDataExtraction.DatumMatches ops env ctx holes(cv,nf)out d->
  SourceFrame.Frame(hiAt ctx 0)(FB.datumCrest d)->
  checkAbsCtorSorts ops env ctx cs os=ret tt->nth_error cs j=Some(cv,nf)->nth_error os j=Some out->
  forall e,In e(FB.normalFields ctx d++FB.resultIndices ctx d)->LI.guarded env e=true.
Proof.
  intros ctx holes cs os j cv nf out d hd hframe habs hc ho e he.
  destruct hd as[[hfields hguards][hn[hout[ty[su[hcrest[hi hsort]]]]]]];cbn[snd]in hn;subst out.
  destruct(AbsoluteFieldChecks.constructor ops env ctx cs os habs j cv nf _ _ hc ho)
    as[fvs[tail[sorts[hlevels[hopen hsorts]]]]].
  rewrite <-hn in hopen,hsorts.
  destruct(SourceFieldInvariants.fields_scoped ops env normal_frame ctx [] _ _ _ _ _ _ _ hfields hframe)as[has[hns hrs]].
  destruct(fieldsD_lengths _ _ _ _ _ _ _ _ _ _ _ hfields)as[hk[ha hnlen]].
  pose proof(proj1(NormalSourceFrames.fields ops env ctx [] normal_frames _ _ _ _ _ _ _ hfields hframe))as hret.
  assert(hdom:FT.readFields(hiAt ctx 0)(map fvarTypeD fvs)=FB.normalFields ctx d).
  { apply(SourceRetainedBounds.opened_fields(FB.datumN d)_ (hiAt ctx 0)fvs tail hopen)with(tail:=readAt(hiAt ctx 0+length(FB.datumNormals d))(FB.datumResult d)).
    - apply SourceFramedReading.scope;exact hret.
    - unfold FB.normalFields;rewrite ConstructorFieldInvariants.readFields_length;exact hnlen.
    - apply(ConstructorU4Slots.closeN_telescope _ _ _ hns);destruct hrs;lia. }
  apply in_app_iff in he as[he|he].
  - rewrite <-hdom in he;apply(read_fields env(map fvarTypeD fvs)(hiAt ctx 0));[|exact he].
    intros t ht;apply in_map_iff in ht as[fv[<- hfv]];apply In_nth_error in hfv as[q hq].
    apply(field_checks _ _ _ _ _ _ _ _ hsorts q fv);[|exact hq].
    rewrite <-(proj1(OpenSyntaxFacts.openPisAtFvars_vars _ _ _ _ _ hopen));apply nth_error_Some;rewrite hq;discriminate.
  - unfold FB.resultIndices in he;apply in_map_iff in he as[arg[<- harg]].
    unfold LI.guarded,readAt;rewrite LI.close.
    eapply forallb_forall;[apply LI.app_args;exact(fields_rest _ _ _ _ _ _ _ _ _ _ _ hfields(infer_inputs _ _ _ hi))|exact harg].
Qed.
End Checked.
End SourceDatumLiterals.
Print Assumptions SourceDatumLiterals.datum.
