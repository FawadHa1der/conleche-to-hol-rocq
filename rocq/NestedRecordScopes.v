(** An actual normalized constructor record reads back entirely into
    the common parameter prefix. Full nested PosD normalization, progressive
    stack provenance and the checked crest frame supply every bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity FlatPosMono NestedPosDeriv
  SourceCallImages SourceNodeReadback SourceFrame SourceFramedReading NestedPosShape
  U4Slots RestoredCtorReading RestoredPathDomains.
Import ListNotations.
Unset Implicit Arguments.
Module NestedRecordScopes.
Import BlockInstallation BlockPositivity FlatPositivityMono NestedPositivity.
Theorem restored:forall ctx prog e,
  Forall(Scoped(ctxNumParams ctx))(ctxParams ctx)->SourceCallImages.Progressive ctx prog->
  Scoped(hiAt ctx(length prog))e->Scoped(ctxNumParams ctx)(replaceFVars(nestHoleImg ctx prog)e).
Proof.
  intros ctx prog e parameters progressive scoped;apply(RestoredPathDomains.replace_scoped e(hiAt ctx(length prog))(ctxNumParams ctx)(nestHoleImg ctx prog)scoped).
  - intros i x image;exact(proj2(SourceCallImages.hole_scoped ctx parameters prog progressive i x image)).
  - split.
    + intros i x low image;exact(SourceCallImages.hole_scoped ctx parameters prog progressive i x image).
    + intros i low absent;destruct(Nat.lt_ge_cases i(ctxNumParams ctx));[assumption|].
      destruct(SourceNodeReadback.hole_present ctx prog i H low)as[x image];rewrite absent in image;discriminate.
Qed.
Lemma fields:forall xs d,NestedPosShape.FieldsFrame d xs->ConstructorU4Slots.FieldsScoped d xs.
Proof.
  induction xs;intros d scoped;[exact I|split;[exact(SourceFramedReading.scope _ _ (proj1 scoped))|apply IHxs;exact(proj2 scoped)]].
Qed.
Theorem record:forall ops env ctx,
  (forall d e nf,opWhnf ops env d e=ret nf->SourceFrame.Frame d e->SourceFrame.Frame d nf)->
  Forall(Scoped(ctxNumParams ctx))(ctxParams ctx)->forall prog hi us ds cv nf crest kinds nds cur trees,
  SourceCallImages.Progressive ctx prog->hi=hiAt ctx(length prog)->
  PosD ops env ctx(tele prog hi nf 0 crest kinds nds cur)trees->SourceFrame.Frame hi crest->
  Scoped(ctxNumParams ctx)(nfType(nestCtorNf ctx prog hi us ds cv nds cur)).
Proof.
  intros ops env ctx normal parameters prog hi us ds cv nf crest kinds nds cur trees progressive depth deriv framed.
  pose proof(NestedPosShape.telescope ops env ctx normal _ _ deriv)as scopes.
  cbn[NestedPosShape.TelescopeOutput]in scopes;rewrite Nat.add_0_r in scopes.
  destruct(scopes framed)as[heads[tail[kindsCount count]]].
  unfold nestCtorNf;cbn[nfType];apply restored;[exact parameters|exact progressive|rewrite <-depth].
  apply RestoredCtorReading.closed_telescope_scope;[apply fields;exact heads|].
  rewrite count;exact(SourceFramedReading.scope _ _ tail).
Qed.
End NestedRecordScopes.
Print Assumptions NestedRecordScopes.record.
