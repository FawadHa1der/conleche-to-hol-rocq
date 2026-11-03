(** Actual curried member-hole values and their tuple-occurrence readings.
    This is the semantic bridge used by LfpAcc, including off-domain
    applications: an ill-fitting full spine is independent of the tuple,
    provided the tuple's fibres are genuine types. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access
  Syntax Denotes Semantics SpineModel HoleMono HoleAcc TupleTower TeleAcc.
Import ListNotations.
Unset Implicit Arguments.
Module MemberHoleFrames.
Module HM := HoleMonotonicity.
Module HA := HoleAccessibility.
Module TA := TelescopeAccessibility.
Module TT := TupleTowers.
Module F := Families.
Module T := Tuples.
Module A := Accessibility.
Section Derived.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Local Notation "x ∈ y" := (P.mem C x y) (at level 50).
Local Notation E := (P.empty C M).
Local Notation Pt := (P.pt C M).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Lemma app_empty : forall x, P.app C M E x = E.
Proof.
  intro x; unfold P.app; destruct (P.decide M (E=Pt)) as [he|hn].
  - exfalso; apply (P.pt_ne_empty M H); symmetry; exact he.
  - apply (P.ext H); intro z; split; intro hz; [|exfalso; exact (P.not_mem_empty M H _ hz)].
    apply (P.union_spec H) in hz as [y [hy hz]]; apply (P.mem_sep M H) in hy as [_ hy]; exfalso; exact (P.not_mem_empty M H _ hy).
Qed.
Lemma app_graph_off : forall f a x, ~ x ∈ a -> P.app C M (P.graph C f a) x = E.
Proof.
  intros f a x hn; unfold P.app; destruct (P.decide M (P.graph C f a=Pt)) as [he|hneq].
  - exfalso; exact (P.graph_ne_pt M H f a he).
  - apply (P.ext H); intro z; split; intro hz; [|exfalso; exact (P.not_mem_empty M H _ hz)].
    apply (P.union_spec H) in hz as [y [hy hz]]; apply (P.mem_sep M H) in hy as [_ hy].
    exfalso; apply (P.mem_graph H) in hy as [b [hb he]]; apply (P.kpair_inj H) in he; destruct he as [he _]; subst b; contradiction.
Qed.
Lemma apps_empty : forall xs, SpineModel.apps E xs = E.
Proof. induction xs; simpl; [reflexivity|change (SpineModel.apps (P.app C M E a) xs=E); rewrite app_empty; exact IHxs]. Qed.
Variables (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat).
Fixpoint holeFam rho fs (g : list V -> V) : V := match fs with
  | [] => g []
  | f::fs => lamV (interp cval env phi rho f) (fun a => holeFam (push a rho) fs (fun xs => g (a::xs)))
  end.
Lemma holeFam_app : forall fs rho xs g, HM.SpineFit cval env phi rho fs xs -> SpineModel.apps (holeFam rho fs g) xs = g xs.
Proof.
  induction fs as [|f fs ih]; intros rho [|a xs] g hf; cbn [HM.SpineFit holeFam SpineModel.apps] in *; try contradiction; [reflexivity|].
  destruct hf as [ha hf]; rewrite (@app_lamV V ST _ _ a ha); exact (ih (push a rho) xs (fun xs=>g(a::xs)) hf).
Qed.
Lemma lamV_pt_body : forall a f, lamV a f = Pt -> forall x, x ∈ a -> f x = Pt.
Proof.
  intros a f he x hx; destruct (P.decide M (f x=Pt)) as [hf|hf]; [exact hf|exfalso].
  exact (@lamV_ne_pt_of V ST a f x hx hf he).
Qed.
Lemma holeFam_eq_pt_iff : forall fs rho g g',
  (forall xs, HM.SpineFit cval env phi rho fs xs -> g xs <> Pt) ->
  (forall xs, HM.SpineFit cval env phi rho fs xs -> g' xs <> Pt) ->
  (holeFam rho fs g = Pt <-> holeFam rho fs g' = Pt).
Proof.
  induction fs as [|f fs ih]; intros rho g g' hg hg'.
  - simpl; split; intros he; [exfalso; exact (hg [] I he)|exfalso; exact (hg' [] I he)].
  - simpl; assert (hk : forall a, a ∈ interp cval env phi rho f ->
      (holeFam (push a rho) fs (fun xs=>g(a::xs))=Pt <-> holeFam (push a rho) fs (fun xs=>g'(a::xs))=Pt)).
    { intros a ha; apply ih; intros xs hxs; [apply hg|apply hg']; split; assumption. }
    split; intros he; apply (@lamV_eq_pt V ST); intros a ha.
    + apply (proj1 (hk a ha)); exact (lamV_pt_body _ _ he a ha).
    + apply (proj2 (hk a ha)); exact (lamV_pt_body _ _ he a ha).
Qed.
Theorem holeFam_nofit : forall fs rho xs g g',
  (forall ys, HM.SpineFit cval env phi rho fs ys -> g ys <> Pt) ->
  (forall ys, HM.SpineFit cval env phi rho fs ys -> g' ys <> Pt) ->
  length xs = length fs -> ~ HM.SpineFit cval env phi rho fs xs ->
  SpineModel.apps (holeFam rho fs g) xs = SpineModel.apps (holeFam rho fs g') xs.
Proof.
  induction fs as [|f fs ih]; intros rho [|a xs] g g' hg hg' hlen hn; simpl in hlen; try discriminate.
  - exfalso; apply hn; exact I.
  - cbn [holeFam SpineModel.apps]; destruct (P.decide M (a ∈ interp cval env phi rho f)) as [ha|ha].
    + rewrite !(@app_lamV V ST _ _ a ha); apply ih; try lia.
      * intros ys hy; apply hg; split; assumption.
      * intros ys hy; apply hg'; split; assumption.
      * intro hf; apply hn; split; assumption.
    + pose proof (holeFam_eq_pt_iff (f::fs) rho g g' hg hg') as hp; cbn [holeFam] in hp.
      destruct (P.decide M (lamV (interp cval env phi rho f) (fun a => holeFam (push a rho) fs (fun xs => g(a::xs)))=Pt)) as [he|he].
      * rewrite he,(proj1 hp he); reflexivity.
      * rewrite (@lamV_eq_graph V ST _ _ he),(@lamV_eq_graph V ST _ _ (fun h=>he(proj2 hp h))).
        change (SpineModel.apps (P.app C M (P.graph C (fun a=>holeFam(push a rho)fs(fun xs=>g(a::xs))) (interp cval env phi rho f)) a) xs =
          SpineModel.apps (P.app C M (P.graph C (fun a=>holeFam(push a rho)fs(fun xs=>g'(a::xs))) (interp cval env phi rho f)) a) xs).
        rewrite !app_graph_off by exact ha; reflexivity.
Qed.
Theorem holeFam_full : forall fs rho xs g, length xs = length fs ->
  (HM.SpineFit cval env phi rho fs xs /\ SpineModel.apps (holeFam rho fs g) xs = g xs) \/
  (~ HM.SpineFit cval env phi rho fs xs /\ (SpineModel.apps (holeFam rho fs g) xs = E \/ SpineModel.apps (holeFam rho fs g) xs = Pt)).
Proof.
  induction fs as [|f fs ih]; intros rho [|a xs] g hl; simpl in hl; try discriminate.
  - left; split; [exact I|reflexivity].
  - cbn [holeFam SpineModel.apps]; destruct (P.decide M (a ∈ interp cval env phi rho f)) as [ha|ha].
    + rewrite (@app_lamV V ST _ _ a ha); destruct (ih (push a rho) xs (fun xs=>g(a::xs)) ltac:(lia)) as [[hf he]|[hn he]].
      * left; split; [split; assumption|exact he].
      * right; split; [intros [_ hf]; contradiction|exact he].
    + right; split; [intros [hf _]; contradiction|].
      destruct (P.decide M (lamV (interp cval env phi rho f) (fun a=>holeFam(push a rho)fs(fun xs=>g(a::xs)))=Pt)) as [he|he].
      * right; rewrite he; change (SpineModel.apps (P.app C M Pt a) xs=Pt); rewrite (P.app_pt C M a); exact (@SpineModel.apps_pt V ST xs).
      * left; rewrite (@lamV_eq_graph V ST _ _ he).
        change (SpineModel.apps (P.app C M (P.graph C (fun a=>holeFam(push a rho)fs(fun xs=>g(a::xs))) (interp cval env phi rho f)) a) xs=E);
        rewrite app_graph_off by exact ha; apply apps_empty.
Qed.
Variables (w k : nat) (u : nat -> nat) (ids : nat -> list Expr) (params : nat -> V).
Definition indices m := TT.towerSet C M (u m) (TT.teleOfFields C M H cval env phi params (ids m)).
Definition holeVal (x : nat -> V) m := holeFam params (ids m) (fun xs=>P.app C M (x m) (TT.tupW C M (u m) xs)).
Definition frame (x : nat -> V) i := if i <? k then holeVal x (k-1-i) else params (i-k).
Lemma frame_hole : forall x m, m<k -> frame x (k-1-m)=holeVal x m.
Proof. intros x m hm; unfold frame; assert (he : (k-1-m <? k)=true) by (apply Nat.ltb_lt; lia); rewrite he; replace (k-1-(k-1-m)) with m by lia; reflexivity. Qed.
Lemma frame_param : forall x i, k<=i -> frame x i=params(i-k).
Proof. intros x i hi; unfold frame; assert (he : (i <? k)=false) by (apply Nat.ltb_ge; exact hi); rewrite he; reflexivity. Qed.
Definition accRel : @HM.FrameRel V := fun rho rho' => exists x y,
  T.InTupleSpace C M w k indices x /\ T.InTupleSpace C M w k indices y /\ rho=frame x /\ rho'=frame y.
Definition MemberQ i n := exists m, m<k /\ i=k-1-m /\ n=length(ids m).
Definition occOf (o : @HA.Occ V) : nat*(V*V) :=
  (k-1-fst o,(TT.tupW C M (u(k-1-fst o)) (fst(snd o)),snd(snd o))).
Definition FitsOcc (o : @HA.Occ V) := HM.SpineFit cval env phi params (ids(k-1-fst o)) (fst(snd o)).
Lemma accRel_refl : forall x, T.InTupleSpace C M w k indices x -> accRel(frame x)(frame x).
Proof. intros x hx; exists x,x; auto. Qed.
Lemma accRel_sym : forall rho rho', accRel rho rho' -> accRel rho' rho.
Proof. intros rho rho' [x [y [hx [hy [-> ->]]]]]; exists y,x; auto. Qed.
Lemma accRel_tagr : forall rho rho', accRel rho rho' -> forall ord, TA.TAgr k ord 0 rho rho'.
Proof.
  intros rho rho' [x [y [hx [hy [-> ->]]]]] ord i; split; [lia|intro hi].
  rewrite !frame_param by lia; reflexivity.
Qed.
Lemma indices_fit : forall m xs, HM.SpineFit cval env phi params (ids m) xs -> TT.tupW C M (u m) xs ∈ indices m.
Proof. intros m xs hf; apply (TT.tupW_mem C M H); apply (TT.fitsS_fields C M H); exact hf. Qed.
Lemma tuple_fibre_ne_pt : forall x, T.InTupleSpace C M w k indices x -> forall m, m<k -> forall xs,
  HM.SpineFit cval env phi params (ids m) xs -> P.app C M (x m) (TT.tupW C M (u m) xs) <> Pt.
Proof.
  intros x hx m hm xs hf; apply (@IsTy_ne_pt V ST); apply (@IsTy_of_mem_typeU V ST w).
  apply (F.strictU_subset_typeU C M H); eapply (F.famSpace_app C M H); [apply hx; exact hm|apply indices_fit; exact hf].
Qed.
Lemma inTup_occOf : forall x o, HA.Adm MemberQ o -> FitsOcc o -> HA.Holds C M H (frame x) o -> A.InTup C M k indices x (occOf o).
Proof.
  intros x [i [xs y]] [m [hm [hi hn]]] hf hh; cbn in hi,hn; subst i; unfold FitsOcc in hf; simpl in hf.
  replace (k-1-(k-1-m)) with m in hf by lia.
  unfold HA.Holds in hh; simpl in hh; rewrite frame_hole in hh by exact hm; unfold holeVal in hh; rewrite (holeFam_app (ids m) params xs _ hf) in hh.
  unfold occOf,A.InTup; simpl; replace (k-1-(k-1-m)) with m by lia; split; [exact hm|split; [apply indices_fit; exact hf|exact hh]].
Qed.
Lemma holds_of_inTup : forall x o, HA.Adm MemberQ o -> FitsOcc o -> A.InTup C M k indices x (occOf o) -> HA.Holds C M H (frame x) o.
Proof.
  intros x [i [xs y]] [m [hm [hi hn]]] hf hh; cbn in hi,hn; subst i; unfold FitsOcc in hf; simpl in hf.
  replace (k-1-(k-1-m)) with m in hf by lia.
  unfold HA.Holds; simpl; rewrite frame_hole by exact hm; unfold holeVal; rewrite (holeFam_app (ids m) params xs _ hf).
  unfold occOf,A.InTup in hh; simpl in hh; replace (k-1-(k-1-m)) with m in hh by lia; tauto.
Qed.
Lemma holds_of_nofit : forall x y, T.InTupleSpace C M w k indices x -> T.InTupleSpace C M w k indices y ->
  forall o, HA.Adm MemberQ o -> ~FitsOcc o -> HA.Holds C M H (frame x) o -> HA.Holds C M H (frame y) o.
Proof.
  intros x y hx hy [i [xs z]] [m [hm [hi hn]]] hf hh; cbn in hi,hn; subst i; unfold FitsOcc in hf; simpl in hf.
  replace (k-1-(k-1-m)) with m in hf by lia.
  unfold HA.Holds in *; cbn [fst snd] in *; rewrite !frame_hole in * by exact hm; unfold holeVal in *.
  pose proof (holeFam_nofit (ids m) params xs _ _ (tuple_fibre_ne_pt x hx m hm) (tuple_fibre_ne_pt y hy m hm) hn hf) as he.
  unfold ST in he; rewrite he in hh; exact hh.
Qed.
Theorem accRel_ptFree : w<>0 -> HA.PtFreeOn C M H MemberQ accRel.
Proof.
  intros hw rho rho' [x [y [hx [hy [-> ->]]]]] i xs [m [hm [hi hn]]] hp; subst i.
  rewrite frame_hole in hp by exact hm; unfold holeVal in hp.
  destruct (holeFam_full (ids m) params xs (fun xs=>P.app C M(x m)(TT.tupW C M(u m)xs)) hn) as [[hf he]|[_ [he|he]]]; unfold ST in he; rewrite he in hp.
  - pose proof (F.famSpace_app C M H w (indices m) (x m) (TT.tupW C M (u m) xs) (hx m hm) (indices_fit m xs hf)) as hs.
    apply (F.mem_strictU_pos C M H w _ hw) in hs; exact (proj2 (proj2 hs) hp).
  - exact (P.not_mem_empty M H Pt hp).
  - exact (P.not_mem_self H Pt hp).
Qed.
End Derived.
End MemberHoleFrames.
Print Assumptions MemberHoleFrames.holeFam_nofit.
Print Assumptions MemberHoleFrames.accRel_ptFree.
