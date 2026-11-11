(** The pinned Nat constructors' actual hole fits, injective encodings,
    and bounded accessibility. The successor support is precisely its
    predecessor, with no assumption that the hole is already omega. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family Omega HoleMono StoredLfpDatum StoredUnaryFamily StoredNatFibre.
Import ListNotations.
Unset Implicit Arguments.
Module StoredNatFits.
Module D:=StoredLfpDatum.
Section Fits.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Definition fits(S:V)(j:nat)(fs:list V):Prop:=
  (j=0 /\fs=[])\/(j=1 /\exists n,fs=[n] /\P.mem C n S).
Definition injection(j:nat)(fs:list V):V:=
  match j with 0=>P.empty C M|S _=>Ordinals.vsucc C(hd(P.empty C M)fs)end.
Definition fields(j:nat):list Expr:=match j with 0=>[]|S _=>[EBVar 0]end.
Lemma fibre:forall S x,P.mem C x(StoredNatFibre.fibre C M S)<->exists j fs,fits S j fs /\x=injection j fs.
Proof.
  intros S x;rewrite(StoredNatFibre.member C M H);split.
  - intros[->|[n[hn ->]]].
    + exists 0,[];split;[left;auto|reflexivity].
    + exists 1,[n];split;[right;split;[reflexivity|exists n;auto]|reflexivity].
  - intros[j[fs[[[-> ->]|[-> [n[-> hn]]]]he]]];[left;exact he|right;exists n;auto].
Qed.
Lemma holes:forall psi rho S j fs,fits S j fs<->j<2 /\
  HoleMonotonicity.SpineFit(fun _ _=>P.empty C M)Env_empty psi(push S rho)(fields j)fs.
Proof.
  intros psi rho S j fs;split.
  - intros[[-> ->]|[-> [n[-> hn]]]];split;try lia;[exact I|split;[exact hn|exact I]].
  - intros[hj hs];destruct j as[|[|j]];try lia.
    + left;split;[reflexivity|destruct fs;[reflexivity|contradiction]].
    + destruct fs as[|n fs];[contradiction|].
      destruct hs as[hn hnil];destruct fs;[|contradiction].
      right;split;[reflexivity|exists n;auto].
Qed.
Lemma nonpoint:forall j fs,injection j fs<>P.pt C M.
Proof.
  intros[|j]fs;[intro he;exact(P.pt_ne_empty M H(eq_sym he))|apply(StoredNatFibre.successor_nonpoint C M H)].
Qed.
Lemma successor_nonempty:forall n,Ordinals.vsucc C n<>P.empty C M.
Proof.
  intros n he;pose proof(@Ordinals.self_mem_vsucc V C H n)as hn;rewrite he in hn;exact(P.not_mem_empty M H n hn).
Qed.
Lemma length_one:forall fs:list V,length fs=1->exists n,fs=[n].
Proof. intros[|n[|m fs]]hl;cbn in hl;try discriminate;exists n;reflexivity. Qed.
Theorem injective:forall j fs j' fs',j<2->j'<2->length fs=length(fields j)->
  length fs'=length(fields j')->injection j fs=injection j' fs'->j=j' /\fs=fs'.
Proof.
  intros j fs j' fs' hj hj' hl hl' he;destruct j as[|[|j]],j' as[|[|j']];try lia.
  - cbn[fields]in hl,hl';apply length_zero_iff_nil in hl;apply length_zero_iff_nil in hl';subst;auto.
  - exfalso;exact(successor_nonempty(hd(P.empty C M)fs')(eq_sym he)).
  - exfalso;exact(successor_nonempty(hd(P.empty C M)fs)he).
  - destruct(length_one fs hl)as[n ->];destruct(length_one fs' hl')as[m ->].
    split;[reflexivity|f_equal;apply(StoredNatFibre.successor_injective C H);exact he].
Qed.
Theorem accessible:exists A,P.mem C A(P.tg C M 1) /\
  forall S j fs,fits S j fs->exists B(g:V->V),Families.Subset C B A /\
    (forall b,P.mem C b B->P.mem C(g b)S) /\
    forall S',(forall b,P.mem C b B->P.mem C(g b)S')->fits S' j fs.
Proof.
  exists(P.unit C M);split.
  - apply(@P.tg_mono V C M H 1 0 (P.unit C M));[lia|apply(P.mem_prop M H);intros z hz;apply(P.mem_sing H)in hz;exact hz].
  - intros S j fs hf;destruct hf as[hz|[hj[n[hfs hn]]]].
    + exists(P.empty C M),(fun _=>P.empty C M);split;[apply(Families.empty_subset C M H)|split].
      * intros b hb;exfalso;exact(P.not_mem_empty M H b hb).
      * intros;left;exact hz.
    + exists(P.unit C M),(fun _=>n);split;[intros b hb;exact hb|split;[intros;exact hn|]].
      intros S' all;right;split;[exact hj|exists n;split;[exact hfs|]].
      apply(all(P.pt C M));apply(P.mem_sing H);reflexivity.
Qed.
End Fits.
End StoredNatFits.
Print Assumptions StoredNatFits.injective.
Print Assumptions StoredNatFits.accessible.
