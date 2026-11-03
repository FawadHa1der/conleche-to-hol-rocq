(** Soundness of every hiE selector and safeIdx. Eliminated checks follow
    from source array lengths and proved arithmetic bounds, not an execution
    oracle. Binary naturals have their standard mathematical interpretation. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBce AguaLBceFacts AguaLBceArithmetic.
Import ListNotations X64Words X64CompilerBin AguaLBce AguaLBceFacts AguaLBceArithmetic.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLBceBounds.
Lemma hiLookup_member x bounds n : hiLookup x bounds=Some n -> In (x,n) bounds.
Proof.
  induction bounds as [|[y m] rest IH]; cbn [hiLookup]; [discriminate|].
  destruct (Nat.eqb x y) eqn:E; intro H.
  - apply Nat.eqb_eq in E; inversion H; subst; left; reflexivity.
  - right; apply IH,H.
Qed.
Theorem hiE_sound l bounds : (forall x n,In (x,n) bounds -> U (AguaL.locals l x)<Z.of_N n) ->
  forall e n v,hiE bounds e=Some n -> AguaL.evalE e l=AguaL.Ok v -> U v<Z.of_N n.
Proof.
  intros HH e; induction e; intros limit v Bound E; cbn [hiE] in Bound; try discriminate.
  - inversion Bound; subst limit; cbn [AguaL.evalE] in E; inversion E; subst v.
    rewrite N2Z.inj_succ,unsignedN_Z; lia.
  - cbn [AguaL.evalE] in E; inversion E; subst v; apply HH; eapply hiLookup_member; exact Bound.
  - cbn [AguaL.evalE] in E; destruct (AguaL.evalE e1 l) as [va|err] eqn:EA; [|discriminate].
    destruct (AguaL.evalE e2 l) as [vb|err] eqn:EB; [|discriminate].
    cbn [AguaL.bind] in E; inversion E; subst v.
    destruct b; cbn [hiE] in Bound; try discriminate.
    + destruct (hiE bounds e1) as [x|] eqn:A; [|discriminate].
      destruct (hiE bounds e2) as [y|] eqn:B; [|discriminate].
      destruct (N.leb (x+y-1) modulusN) eqn:Fit; [|discriminate].
      inversion Bound; subst limit; apply add_bound; [eapply IHe1; eauto|eapply IHe2; eauto|apply N.leb_le,Fit].
    + pose proof (and_bounds va vb) as [AL AR].
      destruct (hiE bounds e1) as [x|] eqn:A.
      * pose proof (IHe1 x va eq_refl eq_refl) as HX; destruct (hiE bounds e2) as [y|] eqn:B.
        -- inversion Bound; subst limit; pose proof (IHe2 y vb eq_refl eq_refl) as HY; rewrite N2Z.inj_min; lia.
        -- inversion Bound; subst limit; lia.
      * pose proof (IHe2 limit vb Bound eq_refl); lia.
    + destruct e2; cbn [hiE] in Bound; try discriminate.
      cbn [AguaL.evalE] in EB; inversion EB; subst vb; inversion Bound; subst limit.
      apply shr_bound; destruct (hiE bounds e1) as [x|] eqn:A.
      * eapply IHe1; eauto.
      * rewrite modulusN_Z; apply (proj2 (U_range va)).
Qed.
Theorem safeIdx_sound fa key index minimum l length j :
  safeIdx fa key index minimum=true -> FHolds fa l -> Z.of_nat minimum<=length ->
  (forall k,key=Some k -> keyLength l k<=length) -> AguaL.evalE index l=AguaL.Ok j -> U j<length.
Proof.
  destruct fa as [fa|]; [|discriminate]; cbn [safeIdx FHolds].
  intros Safe H Minimum Key E; apply orb_true_iff in Safe; destruct Safe as [Upper|Member].
  - destruct (hiE (hi fa) index) as [n|] eqn:B; [|discriminate].
    pose proof (@hiE_sound l (hi fa) (holds_hi H) index n j B E) as Bound.
    apply N.leb_le in Upper; apply N2Z.inj_le in Upper; rewrite nat_N_Z in Upper; lia.
  - destruct key as [k|]; [|discriminate]; apply existsb_exists in Member.
    destruct Member as [[k' e] [InF Eq]]; apply andb_true_iff in Eq; destruct Eq as [K I].
    apply keyEq_eq in K; apply beqP_eq in I; cbn [fst snd] in *; subst k' e.
    destruct (holds_lt H k index InF) as [_ [_ Bound]].
    specialize (Bound j E); specialize (Key k eq_refl); lia.
Qed.
Print Assumptions safeIdx_sound.
End AguaLBceBounds.
