(** Universe comparison and zero-ness data at the pinned upstream
    Kernel/{PropWhen,Level}.lean revision. [None] is resource exhaustion,
    never a negative comparison verdict. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax SetTheory.
Import ListNotations.
Set Implicit Arguments.

Module UniverseCompare.
(** Unlike the legacy substitution helper, absent parameters remain
    parameters. This is necessary for the imax by-cases algorithm. *)
Fixpoint substGo (ks : list Name) (vs : list Level) n := match ks,vs with
  | k::ks,v::vs => if Name_eqb k n then v else substGo ks vs n
  | _,_ => LParam n end.
Fixpoint subst ks vs l := match l with
  | LZero => LZero | LSucc l => LSucc (subst ks vs l)
  | LMax l r => LMax (subst ks vs l) (subst ks vs r)
  | LIMax l r => LIMax (subst ks vs l) (subst ks vs r)
  | LParam n => substGo ks vs n end.
Definition substFn phi ks vs n := Level_eval phi (substGo ks vs n).
Lemma eval_subst : forall l phi ks vs,
  Level_eval phi (subst ks vs l) = Level_eval (substFn phi ks vs) l.
Proof. induction l; intros phi ks vs; simpl; try rewrite IHl; try rewrite IHl1, IHl2; reflexivity. Qed.

Inductive PropWhen := Never | IfAllZero (ps : list Name).
Definition holds (phi : Name -> nat) pw := match pw with
  | Never => false | IfAllZero ps => forallb (fun n => Nat.eqb (phi n) 0) ps end.
Definition isNever pw := match pw with Never => true | _ => false end.
Definition paramsDefined params pw := match pw with
  | Never => true | IfAllZero ps => forallb (fun n => Name_mem n params) ps end.
Definition inter p q := match p,q with
  | IfAllZero ps, IfAllZero qs => IfAllZero (ps++qs) | _,_ => Never end.
Fixpoint bindGo (f : Name -> PropWhen) (ps : list Name) := match ps with [] => IfAllZero [] | p::ps => inter (f p) (bindGo f ps) end.
Definition bindZ (f : Name -> PropWhen) pw := match pw with Never => Never | IfAllZero ps => bindGo f ps end.
Lemma holds_inter : forall phi p q, holds phi (inter p q) = andb (holds phi p) (holds phi q).
Proof. intros phi [|ps] [|qs]; simpl; auto using andb_false_r. apply forallb_app. Qed.
Lemma inter_assoc : forall a b c, inter (inter a b) c = inter a (inter b c).
Proof. intros [|a] [|b] [|c]; simpl; auto. now rewrite app_assoc. Qed.
Lemma inter_nil : forall p, inter p (IfAllZero []) = p.
Proof. intros [|ps]; simpl; auto. now rewrite app_nil_r. Qed.
Lemma bindGo_holds : forall phi f ps,
  holds phi (bindGo f ps) = forallb (fun n => holds phi (f n)) ps.
Proof. intros phi f ps; induction ps; simpl; auto. rewrite holds_inter, IHps; reflexivity. Qed.
Lemma bindGo_append : forall f ps qs, bindGo f (ps++qs) = inter (bindGo f ps) (bindGo f qs).
Proof.
  intros f ps; induction ps as [|p ps ih]; intro qs; simpl.
  - destruct (bindGo f qs); reflexivity.
  - rewrite ih, inter_assoc; reflexivity.
Qed.
Lemma bindZ_inter : forall f p q, bindZ f (inter p q) = inter (bindZ f p) (bindZ f q).
Proof.
  intros f [|ps] [|qs]; simpl; auto. now destruct (bindGo f ps). apply bindGo_append.
Qed.
Fixpoint zeronessOf l := match l with
  | LZero => IfAllZero [] | LSucc _ => Never | LParam n => IfAllZero [n]
  | LMax a b => inter (zeronessOf a) (zeronessOf b) | LIMax _ b => zeronessOf b end.
Definition substPW ks vs pw := bindZ (fun n => zeronessOf (substGo ks vs n)) pw.
Fixpoint isNeverZero l := match l with
  | LZero | LParam _ => false | LSucc _ => true
  | LMax a b => isNeverZero a || isNeverZero b | LIMax _ b => isNeverZero b end.
Lemma zeronessOf_holds : forall l phi,
  holds phi (zeronessOf l) = Nat.eqb (Level_eval phi l) 0.
Proof.
  induction l; intro phi; simpl; auto.
  - rewrite holds_inter, IHl1, IHl2. destruct (Level_eval phi l1), (Level_eval phi l2); reflexivity.
  - rewrite IHl2. unfold imaxNat. destruct (Level_eval phi l2); simpl; auto.
    destruct (Level_eval phi l1); reflexivity.
  - now rewrite andb_true_r.
Qed.
Lemma isNeverZero_sound : forall l, isNeverZero l = true -> forall phi, Level_eval phi l <> 0.
Proof.
  induction l; simpl; intros h phi; try discriminate; try lia.
  - apply orb_true_iff in h as [h|h]; [specialize (IHl1 h phi)|specialize (IHl2 h phi)]; lia.
  - specialize (IHl2 h phi). unfold imaxNat. destruct (Level_eval phi l2); [contradiction|lia].
Qed.

Definition andThen (first : option bool) (second : unit -> option bool) :=
  match first with Some true => second tt | other => other end.
Definition orElse (first : option bool) (second : unit -> option bool) :=
  match first with Some false => second tt | other => other end.
Definition byCases (go : Level -> Level -> Z -> option bool) p l r diff :=
  andThen (go (Level_simplify (subst [p] [LZero] l))
    (Level_simplify (subst [p] [LZero] r)) diff) (fun _ =>
  go (Level_simplify (subst [p] [LSucc (LParam p)] l))
     (Level_simplify (subst [p] [LSucc (LParam p)] r)) diff).
Definition imaxRules (go : Level -> Level -> Z -> option bool) l r diff :=
  match l,r with
  | LIMax _ (LParam p),_ => byCases go p l r diff
  | _,LIMax _ (LParam p) => byCases go p l r diff
  | LIMax a (LIMax x y),_ => go (LMax (LIMax a y) (LIMax x y)) r diff
  | LIMax a (LMax x y),_ => go (Level_simplify (LMax (LIMax a x) (LIMax a y))) r diff
  | _,LIMax x (LIMax j k) => go l (LMax (LIMax x k) (LIMax j k)) diff
  | _,LIMax x (LMax j k) => go l (Level_simplify (LMax (LIMax x j) (LIMax x k))) diff
  | _,_ => None end.
Definition rest (go : Level -> Level -> Z -> option bool) l r diff :=
  match l,r with
  | LParam a,LParam b => Some (Name_eqb a b && Z.leb 0 diff)
  | LParam _,LZero => Some false
  | LZero,LParam _ => Some (Z.leb 0 diff)
  | LSucc s,_ => go s r (diff-1)%Z
  | _,LSucc s => go l s (diff+1)%Z
  | LMax a b,_ => andThen (go a r diff) (fun _ => go b r diff)
  | LParam _,LMax x y | LZero,LMax x y => orElse (go l x diff) (fun _ => go l y diff)
  | LIMax a b,LIMax x y =>
    if Level_eqb a x && Level_eqb b y && Z.leb 0 diff then Some true else imaxRules go l r diff
  | _,_ => imaxRules go l r diff end.
Fixpoint leqCore fuel l r diff := match fuel with
  | 0 => None
  | S fuel => if Level_eqb l LZero && Z.leb 0 diff then Some true
    else if Level_eqb r LZero && Z.ltb diff 0 then Some false
    else rest (leqCore fuel) l r diff end.
Definition defaultFuel := 10000.
Definition leq l r := leqCore defaultFuel (Level_simplify l) (Level_simplify r) 0%Z.
Definition isEquiv l r :=
  if Level_eqb l r then Some true
  else if Level_eqb (Level_simplify l) (Level_simplify r) then Some true
  else andThen (leq l r) (fun _ => leq r l).
Fixpoint isEquivList ls rs := match ls,rs with
  | [],[] => Some true | l::ls,r::rs => andThen (isEquiv l r) (fun _ => isEquivList ls rs)
  | _,_ => Some false end.

(** Fuel is consumed only on recursive comparisons, exactly as upstream.
    This equation also pins the cheap zero short-cuts before case dispatch. *)
Lemma leqCore_step : forall fuel l r d, leqCore (S fuel) l r d =
  if Level_eqb l LZero && Z.leb 0 d then Some true
  else if Level_eqb r LZero && Z.ltb d 0 then Some false
  else rest (leqCore fuel) l r d.
Proof. reflexivity. Qed.
Lemma isEquiv_refl : forall l, isEquiv l l = Some true.
Proof. intro l; unfold isEquiv; rewrite Level_eqb_refl; reflexivity. Qed.

Definition LeqSem l r d := forall phi,
  (Z.of_nat (Level_eval phi l) <= Z.of_nat (Level_eval phi r) + d)%Z.
Definition GoSound (go : Level -> Level -> Z -> option bool) :=
  forall l r d, go l r d = Some true -> LeqSem l r d.

Lemma Level_eval_congr : forall l phi psi,
  (forall n, phi n = psi n) -> Level_eval phi l = Level_eval psi l.
Proof. induction l; intros phi psi h; simpl; try rewrite (IHl phi psi h); try rewrite (IHl1 phi psi h), (IHl2 phi psi h); auto. Qed.
Definition override (phi : Name -> nat) p value n := if Name_eqb p n then value else phi n.
Lemma subst_zero_eval : forall l phi p, phi p = 0 ->
  Level_eval phi (Level_simplify (subst [p] [LZero] l)) = Level_eval phi l.
Proof.
  intros l phi p hp; rewrite Level_eval_simplify, eval_subst.
  apply Level_eval_congr; intro n; unfold substFn; simpl.
  destruct (Name_eqb p n) eqn:he; simpl; auto.
  apply Name_eqb_eq in he; subst n; symmetry; exact hp.
Qed.
Lemma subst_succ_eval : forall l phi p k, phi p = S k ->
  Level_eval (override phi p k) (Level_simplify (subst [p] [LSucc (LParam p)] l)) = Level_eval phi l.
Proof.
  intros l phi p k hp; rewrite Level_eval_simplify, eval_subst.
  apply Level_eval_congr; intro n; unfold substFn; simpl.
  destruct (Name_eqb p n) eqn:he; simpl; unfold override.
  - rewrite Name_eqb_refl. apply Name_eqb_eq in he; subst n; symmetry; exact hp.
  - rewrite he; reflexivity.
Qed.
Lemma byCases_sound : forall go, GoSound go -> forall p l r d,
  byCases go p l r d = Some true -> LeqSem l r d.
Proof.
  intros go hg p l r d h phi; unfold byCases, andThen in h.
  destruct (go (Level_simplify (subst [p] [LZero] l))
    (Level_simplify (subst [p] [LZero] r)) d) as [[|]|] eqn:h0; try discriminate.
  destruct (phi p) as [|k] eqn:hp.
  - pose proof (hg _ _ _ h0 phi) as hh; rewrite !subst_zero_eval in hh by exact hp; exact hh.
  - pose proof (hg _ _ _ h (override phi p k)) as hh.
    rewrite !subst_succ_eval in hh by exact hp; exact hh.
Qed.
Lemma imax_nested : forall a x y,
  imaxNat a (imaxNat x y) = Nat.max (imaxNat a y) (imaxNat x y).
Proof. intros a x [|y]; unfold imaxNat; [reflexivity|]. destruct x; simpl; lia. Qed.
Lemma imax_distrib : forall a x y,
  imaxNat a (Nat.max x y) = Nat.max (imaxNat a x) (imaxNat a y).
Proof. intros a [|x] [|y]; unfold imaxNat; simpl; lia. Qed.

Lemma imaxRules_sound : forall go, GoSound go -> forall l r d,
  imaxRules go l r d = Some true -> LeqSem l r d.
Proof.
  intros go hg l r d h; unfold imaxRules in h.
  repeat match type of h with
    | context [match ?x with _ => _ end] => destruct x eqn:?
    end; try discriminate;
    try (eapply byCases_sound; eauto; fail).
  all: intro phi; pose proof (hg _ _ _ h phi) as hh;
    rewrite ?Level_eval_simplify in hh; cbn [Level_eval] in *;
    rewrite <- ?imax_nested, <- ?imax_distrib in hh; exact hh.
Qed.
Lemma andThen_true : forall a b, andThen a b = Some true -> a = Some true /\ b tt = Some true.
Proof. intros [[|]|] b h; simpl in h; try discriminate; auto. Qed.
Lemma orElse_true : forall a b, orElse a b = Some true -> a = Some true \/ b tt = Some true.
Proof. intros [[|]|] b h; simpl in h; try discriminate; auto. Qed.

Lemma rest_sound : forall go, GoSound go -> forall l r d,
  rest go l r d = Some true -> LeqSem l r d.
Proof.
  intros go hg l r d h.
  destruct l as [|l|a b|a b|n]; destruct r as [|r|x y|x y|m]; cbn [rest] in h;
    try discriminate; try (eapply imaxRules_sound; eauto; fail).
  all: try (intro phi; pose proof (hg _ _ _ h phi) as hh;
    cbn [Level_eval] in *; rewrite ?Nat2Z.inj_succ in *; lia; fail).
  all: try (apply andThen_true in h as [h1 h2]; intro phi;
    pose proof (hg _ _ _ h1 phi) as hh1; pose proof (hg _ _ _ h2 phi) as hh2;
    cbn [Level_eval] in *; rewrite ?Nat2Z.inj_max in *; lia; fail).
  all: try (apply orElse_true in h as [h1|h2]; intro phi;
    [pose proof (hg _ _ _ h1 phi) as hh|pose proof (hg _ _ _ h2 phi) as hh];
    cbn [Level_eval] in *; rewrite ?Nat2Z.inj_max in *; lia; fail).
  - inversion h as [h0]; apply Z.leb_le in h0. intro phi; cbn [Level_eval]; lia.
  - destruct (Level_eqb a x && Level_eqb b y && Z.leb 0 d) eqn:he.
    + apply andb_true_iff in he as [he hd]; apply andb_true_iff in he as [ha hb].
      apply Level_eqb_eq in ha; apply Level_eqb_eq in hb; subst x y.
      apply Z.leb_le in hd; intro phi; lia.
    + eapply imaxRules_sound; eauto.
  - inversion h as [he]; apply andb_true_iff in he as [hn hd].
    apply Name_eqb_eq in hn; subst m; apply Z.leb_le in hd.
    intro phi; cbn [Level_eval]; lia.
Qed.
Theorem leqCore_sound : forall fuel, GoSound (leqCore fuel).
Proof.
  induction fuel as [|fuel ih]; intros l r d h; [discriminate|].
  rewrite leqCore_step in h.
  destruct (Level_eqb l LZero && Z.leb 0 d) eqn:hz.
  - apply andb_true_iff in hz as [hl hd]; apply Level_eqb_eq in hl; subst l.
    apply Z.leb_le in hd; intro phi; cbn [Level_eval]; lia.
  - destruct (Level_eqb r LZero && Z.ltb d 0); [discriminate|].
    eapply rest_sound; eauto.
Qed.
Theorem leq_sound : forall l r, leq l r = Some true -> forall phi, Level_eval phi l <= Level_eval phi r.
Proof.
  intros l r h phi; pose proof (leqCore_sound defaultFuel _ _ _ h phi) as hh.
  rewrite !Level_eval_simplify in hh; lia.
Qed.
Theorem isEquiv_sound : forall l r, isEquiv l r = Some true ->
  forall phi, Level_eval phi l = Level_eval phi r.
Proof.
  intros l r h phi; unfold isEquiv in h.
  destruct (Level_eqb l r) eqn:he; [apply Level_eqb_eq in he; now subst r|].
  destruct (Level_eqb (Level_simplify l) (Level_simplify r)) eqn:hs.
  - apply Level_eqb_eq in hs; rewrite <- (Level_eval_simplify phi l),
      <- (Level_eval_simplify phi r), hs; reflexivity.
  - apply andThen_true in h as [hl hr]; apply Nat.le_antisymm; apply leq_sound; assumption.
Qed.
Theorem isEquivList_sound : forall ls rs, isEquivList ls rs = Some true ->
  forall phi, map (Level_eval phi) ls = map (Level_eval phi) rs.
Proof.
  induction ls as [|l ls ih]; intros [|r rs] h phi; simpl in *; try discriminate; auto.
  apply andThen_true in h as [hl hs]. f_equal; [apply isEquiv_sound|apply ih]; assumption.
Qed.

Lemma combining_zero : forall a b,
  Level_combining a b = LZero <-> a = LZero /\ b = LZero.
Proof. destruct a,b; simpl; split; intro h; try discriminate; intuition congruence. Qed.
Lemma simplified_imax_zero : forall ls rs,
  (if Level_eqb ls LZero || Level_eqb ls (LSucc LZero) then rs
   else match rs with LZero => LZero | LSucc _ => Level_combining ls rs | _ => LIMax ls rs end) = LZero
  <-> rs = LZero.
Proof.
  intros ls rs; destruct (Level_eqb ls LZero || Level_eqb ls (LSucc LZero)); [reflexivity|].
  destruct rs; try (split; congruence).
  rewrite combining_zero; split; intros; intuition congruence.
Qed.
Lemma simplify_zero_iff : forall l,
  Level_simplify l = LZero <-> Level_eval (fun _ => 1) l = 0.
Proof.
  induction l; cbn [Level_simplify Level_eval]; try (split; congruence).
  - rewrite combining_zero, IHl1, IHl2. lia.
  - rewrite simplified_imax_zero, IHl2. unfold imaxNat.
    destruct (Level_eval (fun _ => 1) l2); [tauto|lia].
Qed.
(** The parser's K-metadata check asks only whether a sort is always zero.
    This fast path has the exact upstream verdict despite the full general
    comparator retaining an exhausted/unknown result. *)
Theorem isEquiv_zero_iff : forall l,
  isEquiv l LZero = Some true <-> Level_simplify l = LZero.
Proof.
  intro l; split.
  - intro h; apply simplify_zero_iff; exact (@isEquiv_sound l LZero h (fun _ => 1)).
  - intro h; unfold isEquiv; destruct (Level_eqb l LZero); [reflexivity|].
    rewrite h; reflexivity.
Qed.
Theorem legacy_zero_test_exact : forall l,
  Level_isEquiv l LZero = true <-> isEquiv l LZero = Some true.
Proof.
  intro l; rewrite isEquiv_zero_iff; unfold Level_isEquiv.
  rewrite orb_true_iff, !Level_eqb_eq; simpl.
  split; intros h; [destruct h as [->|h]; auto|auto].
Qed.

(** Acceptance projection for the legacy bool-returning checker. The full
    comparator retains [None] separately; this projection only certifies
    successful comparisons, pending a typed error result for that checker. *)
Definition acceptEquiv l r := match isEquiv l r with Some true => true | _ => false end.
Definition acceptEquivList ls rs := match isEquivList ls rs with Some true => true | _ => false end.
Lemma acceptEquiv_true : forall l r, acceptEquiv l r = true <-> isEquiv l r = Some true.
Proof. intros; unfold acceptEquiv; destruct (isEquiv l r) as [[|]|]; split; intro h; try discriminate; reflexivity. Qed.
Lemma acceptEquivList_true : forall ls rs, acceptEquivList ls rs = true <-> isEquivList ls rs = Some true.
Proof. intros; unfold acceptEquivList; destruct (isEquivList ls rs) as [[|]|]; split; intro h; try discriminate; reflexivity. Qed.
Lemma acceptEquiv_sound : forall l r phi, acceptEquiv l r = true -> Level_eval phi l = Level_eval phi r.
Proof. intros; apply isEquiv_sound; now apply acceptEquiv_true. Qed.
Lemma acceptEquivList_sound : forall ls rs phi, acceptEquivList ls rs = true ->
  map (Level_eval phi) ls = map (Level_eval phi) rs.
Proof. intros; apply isEquivList_sound; now apply acceptEquivList_true. Qed.
Lemma substFn_eval_congr : forall phi ks us vs,
  map (Level_eval phi) us = map (Level_eval phi) vs ->
  forall n, Level_substFn phi ks us n = Level_substFn phi ks vs n.
Proof.
  intros phi ks; induction ks as [|k ks ih]; intros [|u us] [|v vs] he n;
    unfold Level_substFn in *; simpl in *; try discriminate; auto.
  inversion he; destruct (Name_eqb k n); [assumption|apply ih; assumption].
Qed.
Lemma substFn_acceptEquiv_congr : forall phi ks us vs,
  acceptEquivList us vs = true ->
  forall n, Level_substFn phi ks us n = Level_substFn phi ks vs n.
Proof. intros phi ks us vs h; apply substFn_eval_congr; now apply acceptEquivList_sound. Qed.

End UniverseCompare.
Print Assumptions UniverseCompare.leqCore_sound.
Print Assumptions UniverseCompare.isEquiv_sound.
