(** Soundness of forward-analysis insertion, bounded retention, kills and
    branch joins. These are source-state facts, independent of code execution. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBce AguaLBceFacts AguaLBceBounds.
Import ListNotations X64Words AguaLBce AguaLBceFacts AguaLBceBounds.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLBceOperations.
Lemma firstn_member A n (xs : list A) x : In x (firstn n xs) -> In x xs.
Proof. intro H; rewrite <-(firstn_skipn n xs); apply in_or_app; left; exact H. Qed.
Theorem holds_addLt fa l k e : Holds fa l ->
  (pure e=true -> keyPure k=true -> forall v,AguaL.evalE e l=AguaL.Ok v -> U v<keyLength l k) ->
  Holds (addLt fa k e) l.
Proof.
  intros H Bound; unfold addLt; destruct (pure e && keyPure k && negb (existsb _ (lt fa))) eqn:Add; [|exact H].
  apply andb_true_iff in Add; destruct Add as [Pure _]; apply andb_true_iff in Pure; destruct Pure as [PE PK].
  constructor.
  - intros key expr Member; apply firstn_member in Member; cbn [In] in Member; destruct Member as [Same|Member].
    + inversion Same; subst key expr; split; [exact PE|]; split; [exact PK|apply Bound; assumption].
    + exact (holds_lt H key expr Member).
  - exact (holds_hi H).
Qed.
Definition LoadsOk l xs := forall k e,In (k,e) xs -> forall v,AguaL.evalE e l=AguaL.Ok v -> U v<keyLength l k.
Lemma loads_nil l : LoadsOk l [].
Proof. intros k e H; contradiction. Qed.
Lemma loads_append l a b : LoadsOk l a -> LoadsOk l b -> LoadsOk l (a++b).
Proof. intros A B k e H; apply in_app_or in H; destruct H; [apply A|apply B]; assumption. Qed.
Lemma loads_cons l key index xs j n : AguaL.evalE index l=AguaL.Ok j -> U j<n -> keyLength l key=n ->
  LoadsOk l xs -> LoadsOk l ((key,index)::xs).
Proof.
  intros E Bound Len Rest k e [Same|Member] v V.
  - inversion Same; subst k e; rewrite E in V; inversion V; subst v; rewrite Len; exact Bound.
  - exact (Rest k e Member v V).
Qed.
Lemma loads_opt l key index j n : AguaL.evalE index l=AguaL.Ok j -> U j<n ->
  (forall k,key=Some k -> keyLength l k=n) -> LoadsOk l (optLoad key index).
Proof. intros E B K; destruct key; [eapply loads_cons; [exact E|exact B|apply K; reflexivity|apply loads_nil]|apply loads_nil]. Qed.
Theorem holds_addLoads fa l xs : Holds fa l -> LoadsOk l xs -> Holds (addLoads fa xs) l.
Proof.
  revert fa; induction xs as [|[k e] rest IH]; intros fa H Loads; [exact H|].
  apply IH.
  - apply holds_addLt; [exact H|intros _ _ v E; eapply Loads; [left; reflexivity|exact E]].
  - intros key expr Member; apply Loads; right; exact Member.
Qed.
Lemma kill_lt_member fa x k e : In (k,e) (lt (kill fa x)) ->
  In (k,e) (lt fa) /\ keyReadsV x k=false /\ readsV x e=false.
Proof.
  cbn [kill lt]; rewrite filter_In; intros [Member Keep]; cbn [fst snd] in Keep.
  apply andb_true_iff in Keep; destruct Keep as [K E]; apply negb_true_iff in K,E; auto.
Qed.
Lemma kill_hi_member fa x y n : In (y,n) (hi (kill fa x)) -> In (y,n) (hi fa) /\ y<>x.
Proof.
  cbn [kill hi]; rewrite filter_In; intros [Member Keep]; cbn [fst] in Keep.
  apply negb_true_iff,Nat.eqb_neq in Keep; auto.
Qed.
Lemma killAll_lt_member fa xs k e : In (k,e) (lt (killAll fa xs)) ->
  In (k,e) (lt fa) /\ forall x,In x xs -> keyReadsV x k=false /\ readsV x e=false.
Proof.
  revert fa; induction xs as [|x xs IH]; intros fa Member; cbn [killAll] in Member.
  - split; [exact Member|intros y H; contradiction].
  - destruct (IH _ Member) as [Inner Rest]; destruct (@kill_lt_member fa x k e Inner) as [Outer Local].
    split; [exact Outer|intros y [Eq|InY]; [subst y; exact Local|apply Rest,InY]].
Qed.
Lemma killAll_hi_member fa xs y n : In (y,n) (hi (killAll fa xs)) -> In (y,n) (hi fa) /\ ~In y xs.
Proof.
  revert fa; induction xs as [|x xs IH]; intros fa Member; cbn [killAll] in Member.
  - split; [exact Member|intro H; contradiction].
  - destruct (IH _ Member) as [Inner Rest]; destruct (@kill_hi_member fa x y n Inner) as [Outer Local].
    split; [exact Outer|intros [Eq|InY]; [apply Local; symmetry; exact Eq|apply Rest,InY]].
Qed.
Theorem holds_killAll fa l l' xs : Holds fa l ->
  (forall y,~In y xs -> AguaL.locals l' y=AguaL.locals l y) -> SameSizes l l' -> Holds (killAll fa xs) l'.
Proof.
  intros H Loc Sizes; assert (Old : Holds (killAll fa xs) l).
  { constructor.
    - intros k e Member; apply (holds_lt H k e); exact (proj1 (@killAll_lt_member fa xs k e Member)).
    - intros y n Member; apply (holds_hi H y n); exact (proj1 (@killAll_hi_member fa xs y n Member)). }
  eapply holds_frame; [exact Old| | |exact Sizes].
  - intros k e Member y Reads; apply Loc; intro InY.
    destruct (proj2 (@killAll_lt_member fa xs k e Member) y InY) as [K E]; rewrite K,E in Reads; discriminate.
  - intros y n Member; apply Loc; exact (proj2 (@killAll_hi_member fa xs y n Member)).
Qed.
Theorem holds_kill fa l l' x : Holds fa l ->
  (forall y,y<>x -> AguaL.locals l' y=AguaL.locals l y) -> SameSizes l l' -> Holds (kill fa x) l'.
Proof.
  intros H Loc Sizes; change (Holds (killAll fa [x]) l').
  eapply holds_killAll; [exact H|intros y Not; apply Loc; intro E; apply Not; left; symmetry; exact E|exact Sizes].
Qed.
Lemma filterMap_member A B (f : A -> option B) xs y : In y (filterMap f xs) ->
  exists x,In x xs /\ f x=Some y.
Proof.
  induction xs as [|x xs IH]; cbn [filterMap]; [contradiction|].
  destruct (f x) as [z|] eqn:F.
  - intros [Eq|Member].
    + subst z; exists x; split; [left; reflexivity|exact F].
    + destruct (IH Member) as [a [M Aeq]]; exists a; split; [right; exact M|exact Aeq].
  - intro Member; destruct (IH Member) as [a [M Aeq]]; exists a; split; [right; exact M|exact Aeq].
Qed.
Theorem holds_join a b l : FHolds a l \/ FHolds b l -> FHolds (joinF a b) l.
Proof.
  destruct a as [fa|],b as [fb|]; cbn [joinF FHolds]; intro H; try tauto.
  destruct H as [HA|HB]; constructor.
  - intros k e Member; apply filter_In in Member; destruct Member as [Member _]; exact (holds_lt HA k e Member).
  - intros x n Member; apply filterMap_member in Member; destruct Member as [[y m] [Member Eq]].
    cbn [fst snd] in Eq; destruct (hiLookup y (hi fb)) as [p|] eqn:Look; [|discriminate].
    inversion Eq; subst x n; pose proof (holds_hi HA y m Member); rewrite N2Z.inj_max; lia.
  - intros k e Member; apply filter_In in Member; destruct Member as [_ Keep]; apply existsb_exists in Keep.
    destruct Keep as [[key expr] [Member Eq]]; cbn [fst snd] in Eq; apply andb_true_iff in Eq; destruct Eq as [K E].
    apply keyEq_eq in K; apply beqP_eq in E; subst k e; exact (holds_lt HB key expr Member).
  - intros x n Member; apply filterMap_member in Member; destruct Member as [[y m] [Member Eq]].
    cbn [fst snd] in Eq; destruct (hiLookup y (hi fb)) as [p|] eqn:Look; [|discriminate].
    inversion Eq; subst x n; pose proof (holds_hi HB y p (@hiLookup_member y (hi fb) p Look)); rewrite N2Z.inj_max; lia.
Qed.
Print Assumptions holds_join.
End AguaLBceOperations.
