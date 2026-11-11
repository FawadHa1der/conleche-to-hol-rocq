(** Source major reduction preserves an actual fitted LFP major also when
    the payload universe is Prop. In the Prop branch both typed values are
    the proof point; in a positive universe strictU derives nonpointness.
    No global nonpoint-major premise or new metatheory is required. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Syntax Denotes Semantics
  OpenTyping SourceClaims SourceComparisonValues.
Unset Implicit Arguments.
Module LfpMajorAgreement.
Import OpenTyping.
Section Agreement.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(w k:nat)(indices:nat->V)(operator:(nat->V)->nat->V).
Local Abbreviation carrier:=(Tuples.lfpTuple C M w k indices operator).
Lemma strict:forall m i,m<k->i ∈ˢ indices m->P.app C M(carrier m)i ∈ˢ Families.strictU C M w.
Proof.
  intros m i hm hi;exact(Families.famSpace_app C M H w(indices m)(carrier m)i
    (Tuples.lfpTuple_mem C M H w k indices operator m hm)hi).
Qed.
Theorem point:forall m i x,w=0->m<k->i ∈ˢ indices m->x ∈ˢ P.app C M(carrier m)i->x=pt.
Proof.
  intros m i x hw hm hi hx;pose proof(strict m i hm hi)as hty;destruct w;[|discriminate].
  exact(proj1(P.mem_prop M H _ )hty x hx).
Qed.
Theorem proper:forall m i x,w<>0->m<k->i ∈ˢ indices m->x ∈ˢ P.app C M(carrier m)i->x<>pt.
Proof.
  intros m i x hw hm hi hx he;pose proof(strict m i hm hi)as hty.
  destruct(proj1(Families.mem_strictU_pos C M H w _ hw)hty)as[hU[hT hn]].
  apply hn;exact(eq_ind x(fun v=>v ∈ˢ P.app C M(carrier m)i)hx pt he).
Qed.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat).
Local Abbreviation cval:=(em_cval model).
Theorem reading:forall m i dep major prepared gamma rho,
  m<k->i ∈ˢ indices m->
  SourceClaims.Red env model phi dep major prepared->
  SourceComparisonValues.Ready env model phi dep gamma rho major->Sat cval env phi gamma rho->
  interp cval env phi rho(readAt dep major) ∈ˢ P.app C M(carrier m)i->
  interp cval env phi rho(readAt dep prepared) ∈ˢ P.app C M(carrier m)i->
  interp cval env phi rho(readAt dep major)=interp cval env phi rho(readAt dep prepared).
Proof.
  intros m i dep major prepared gamma rho hm hi hr[[hf[hc hg]]hw]hs hmajor hprepared.
  destruct(Nat.eq_dec w 0)as[hz|hz].
  - exact(eq_trans(point m i _ hz hm hi hmajor)(eq_sym(point m i _ hz hm hi hprepared))).
  - exact(proj2(proj2(proj2(hr hf))gamma rho hc hs hg hw(proper m i _ hz hm hi hmajor))).
Qed.
End Agreement.
End LfpMajorAgreement.
Print Assumptions LfpMajorAgreement.reading.
