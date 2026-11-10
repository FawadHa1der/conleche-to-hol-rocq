(** Well-denotation, as well as interpretation, ignores the source's
    unused de Bruijn slots. This permits erased structure fields to differ
    from their payload representatives when the checked dependent type
    does not inspect them. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics HoleMono.
Unset Implicit Arguments.
Module SourceUnusedDenotation.
Module HM:=HoleMonotonicity.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem forward:forall e p rho rho',HM.NoBVar p e->HM.AgreeOff p rho rho'->
  WellDenoted cval env phi rho e->WellDenoted cval env phi rho' e.
Proof.
  induction e as[i|idx ty ih|u|c us|f ihf a iha|A ihA b ihb|A ihA B ihB|A ihA v ihv b ihb|lit|T i sub ih];
    intros p rho rho' hn hr hw;cbn[HM.NoBVar WellDenoted]in hn,hw|-*;try exact hw;try contradiction.
  - destruct hn as[hf ha];destruct hw as[wf[wa[mode[D[B[hslot[hm[hprop htype]]]]]]]].
    split;[exact(ihf p rho rho' hf hr wf)|split;[exact(iha p rho rho' ha hr wa)|]].
    exists mode,D,B;rewrite <-(HM.interp_noBVar cval env phi f p rho rho' hf hr),
      <-(HM.interp_noBVar cval env phi a p rho rho' ha hr);auto.
  - destruct hn as[hA hb];destruct hw as[wA[tA[wb[B[hmem htypes]]]]].
    rewrite <-(HM.interp_noBVar cval env phi A p rho rho' hA hr).
    split;[exact(ihA p rho rho' hA hr wA)|split;[exact tA|split]].
    + intros x hx;exact(ihb _ _ _ hb(HM.agreeOff_push p rho rho' x hr)(wb x hx)).
    + exists B;split;[|exact htypes].
      intros x hx;rewrite <-(HM.interp_noBVar cval env phi b _ _ _ hb(HM.agreeOff_push p rho rho' x hr));exact(hmem x hx).
  - destruct hn as[hA hB];destruct hw as[wA[tA[wB tB]]].
    rewrite <-(HM.interp_noBVar cval env phi A p rho rho' hA hr).
    split;[exact(ihA p rho rho' hA hr wA)|split;[exact tA|split]].
    + intros x hx;exact(ihB _ _ _ hB(HM.agreeOff_push p rho rho' x hr)(wB x hx)).
    + intros x hx;rewrite <-(HM.interp_noBVar cval env phi B _ _ _ hB(HM.agreeOff_push p rho rho' x hr));exact(tB x hx).
  - destruct hn as[hA[hv hb]];destruct hw as[wv wb].
    rewrite <-(HM.interp_noBVar cval env phi v p rho rho' hv hr).
    split;[exact(ihv p rho rho' hv hr wv)|exact(ihb _ _ _ hb(HM.agreeOff_push p rho rho' _ hr)wb)].
  - destruct hw as[entry hs];split;[exact entry|exact(ih p rho rho' hn hr hs)].
Qed.
Theorem equivalent:forall e p rho rho',HM.NoBVar p e->HM.AgreeOff p rho rho'->
  (WellDenoted cval env phi rho e<->WellDenoted cval env phi rho' e).
Proof.
  intros e p rho rho' hn hr;split;[exact(forward e p rho rho' hn hr)|].
  apply(forward e p rho' rho hn);intros i hi;symmetry;exact(hr i hi).
Qed.
End Reading.
End SourceUnusedDenotation.
Print Assumptions SourceUnusedDenotation.equivalent.
