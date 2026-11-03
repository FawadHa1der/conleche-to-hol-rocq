(** The source index universe is the join of the checked index sorts,
    independently of the family's payload sort. At join zero all fitting
    index fields are propositions, supplying the exact tuple projection
    condition used by the curried recursor. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall TupleTower HoleMono.
Import ListNotations.
Unset Implicit Arguments.
Module IndexUniverse.
Import BlockInstallation.
Definition ofSorts(phi:Name->nat)(sorts:list Level):=fold_left Nat.max(map(Level_eval phi)sorts)0.
Lemma max_fold:forall xs a,fold_left Nat.max xs a=Nat.max a(fold_right Nat.max 0 xs).
Proof.
  induction xs;intro a0;simpl;[rewrite Nat.max_0_r;reflexivity|rewrite IHxs,Nat.max_assoc;reflexivity].
Qed.
Lemma sort_le:forall phi sorts j u,nth_error sorts j=Some u->Level_eval phi u<=ofSorts phi sorts.
Proof.
  intros phi sorts j u hu;unfold ofSorts;rewrite max_fold,Nat.max_0_l.
  apply nth_error_In in hu;induction sorts;simpl in *;[contradiction|destruct hu as[->|hu];[apply Nat.le_max_l|]].
  eapply Nat.le_trans;[apply IHsorts;exact hu|apply Nat.le_max_r].
Qed.
Theorem checked_rows:forall ops env prop large s np fvs args n sorts,
  checkStructFieldSortsI ops env prop large s np fvs args n=ret sorts->
  length sorts=n /\ forall j,j<n->exists fv ty u,nth_error fvs j=Some fv /\ nth_error sorts j=Some u /\
    opInfer ops env(np+j)(fvarTypeD fv)=ret ty /\ opEnsureSort ops env(np+j)ty=ret u.
Proof.
  intros ops env prop large s np fvs args n;induction n;intros sorts hr;cbn[checkStructFieldSortsI]in hr.
  - inversion hr;subst;split;[reflexivity|intros;lia].
  - apply bind_ok in hr as[fv[hfv hr]];apply bind_ok in hr as[ty[ht hr]];apply bind_ok in hr as[u[hu hr]].
    apply bind_ok in hr as[[] [hg hr]];apply bind_ok in hr as[us[hus hr]];inversion hr;subst sorts.
    apply unwrap_ok in hfv;destruct(IHn us hus)as[hlen hrows];split;[rewrite length_app;simpl;lia|].
    intros j hj;destruct(Nat.lt_ge_cases j n)as[hjn|hjn].
    + destruct(hrows j hjn)as[fv'[ty'[u'[hf'[hu'[ht' hs']]]]]];exists fv',ty',u';split;[exact hf'|split;[rewrite nth_error_app1 by lia;exact hu'|auto]].
    + assert(j=n)by lia;subst j;exists fv,ty,u;split;[exact hfv|split;[rewrite nth_error_app2 by lia;rewrite hlen,Nat.sub_diag;reflexivity|auto]].
Qed.
Theorem checked_block_rows:forall ops env p members out,
  checkBlockIdxSorts ops env p members=ret out->length out=length members /\
  forall m ms cv,nth_error members m=Some(ms,cv)->exists fvs leaf sorts,
    nth_error out m=Some sorts /\
    openPisAtFvars(InductiveBlocks.bs_nP p+InductiveBlocks.ms_nIdx ms)(cv_type cv)0=Some(fvs,leaf) /\
    checkStructFieldSortsI ops env true false(InductiveBlocks.bs_resSort p)(InductiveBlocks.bs_nP p)
      (skipn(InductiveBlocks.bs_nP p)fvs)[](InductiveBlocks.ms_nIdx ms)=ret sorts.
Proof.
  intros ops env p members;induction members as[|[ms0 cv0]members ih];intros out hr;cbn[checkBlockIdxSorts]in hr.
  - inversion hr;subst;split;[reflexivity|intros[|m]ms cv hm;discriminate].
  - apply bind_ok in hr as[[fvs leaf][ho hr]];apply bind_ok in hr as[sorts[hs hr]];
      apply bind_ok in hr as[rest[ht hr]];inversion hr;subst out;apply unwrap_ok in ho.
    destruct(ih rest ht)as[hlen hrows];split;[simpl;congruence|].
    intros[|m]ms cv hm;cbn[nth_error]in hm|-*.
    + inversion hm;subst;exists fvs,leaf,sorts;auto.
    + exact(hrows m ms cv hm).
Qed.
Section Semantics.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Fixpoint Sorted rho fs sorts:Prop:=match fs,sorts with
  |[],[]=>True
  |f::fs,u::sorts=>interp cval env phi rho f ∈ˢ typeU(Level_eval phi u) /\
    forall x,x ∈ˢ interp cval env phi rho f->Sorted(push x rho)fs sorts
  |_,_=>False end.
Theorem sorted_bound:forall fs sorts rho w,Sorted rho fs sorts->
  (forall j u,nth_error sorts j=Some u->Level_eval phi u<=w)->
  TupleTowers.BoundS C M w(TupleTowers.teleOfFields C M H cval env phi rho fs).
Proof.
  induction fs as[|f fs ih];intros[|u sorts]rho w hs hw;cbn[Sorted]in hs;try contradiction;[exact I|].
  destruct hs as[hf hs];cbn[TupleTowers.teleOfFields TupleTowers.BoundS];split.
  - apply(@P.tg_mono V C M H w(Level_eval phi u)(interp cval env phi rho f)(hw 0 u eq_refl)).
    exact(@mem_univ_of_mem_typeU V ST(Level_eval phi u)_ hf).
  - intros x hx;apply(ih sorts(push x rho)w(hs x hx));intros j u' hu';exact(hw(S j)u' hu').
Qed.
Theorem sorted_prop:forall fs sorts rho,Sorted rho fs sorts->
  (forall j u,nth_error sorts j=Some u->Level_eval phi u=0)->
  TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval env phi rho fs).
Proof.
  induction fs as[|f fs ih];intros[|u sorts]rho hs hw;cbn[Sorted]in hs;try contradiction;[exact I|].
  destruct hs as[hf hs];cbn[TupleTowers.teleOfFields TupleTowers.PropS];split.
  - rewrite(hw 0 u eq_refl)in hf;exact hf.
  - intros x hx;apply(ih sorts(push x rho)(hs x hx));intros j u' hu';exact(hw(S j)u' hu').
Qed.
Theorem index_bound:forall fs sorts rho,Sorted rho fs sorts->
  TupleTowers.BoundS C M(ofSorts phi sorts)(TupleTowers.teleOfFields C M H cval env phi rho fs).
Proof. intros fs sorts rho hs;apply(sorted_bound fs sorts rho _ hs);apply sort_le. Qed.
Theorem index_zero_prop:forall fs sorts rho,Sorted rho fs sorts->ofSorts phi sorts=0->
  TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval env phi rho fs).
Proof. intros fs sorts rho hs hz;apply(sorted_prop fs sorts rho hs);intros j u hu;pose proof(sort_le phi sorts j u hu);lia. Qed.
End Semantics.
End IndexUniverse.
Print Assumptions IndexUniverse.index_zero_prop.
