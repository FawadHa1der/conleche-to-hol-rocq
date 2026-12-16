(** Prefix safety for the parser writers. A loop can publish and return
    before taking a back edge. Every reachable iteration gets the same
    invariant, independent of whether a later statement succeeds. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLCapacityWords
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLProtectedControlCell AguaLPendingSliceSingle AguaLPendingSliceCopies
  AguaLPendingSliceDirect AguaLPendingSliceBounds AguaLPendingSliceGuards
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLCapacityWords
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLProtectedControlCell AguaLPendingSliceSingle AguaLPendingSliceCopies
  AguaLPendingSliceBounds AguaLPendingSliceGuards.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceCount.
Local Notation P := AguaCheckerSourceProgram.

Definition Keeps (Q : state -> Prop) c :=
  forall k s t, Q s -> step P (exec P k) c s = Ok (Normal,t) -> Q t.
Fixpoint Track k c s {struct c} : Prop :=
  match c with
  | Seq a b => Track k a s /\ forall mid,
      step P (exec P (Nat.pred k)) a s = Ok (Normal,mid) -> Track k b mid
  | Ite _ a b => Track k a s /\ Track k b s
  | While _ a => exists Q : state -> Prop, Q s /\ Keeps Q a /\ forall n u, Q u -> Track n a u
  | St64 _ _ _ => AguaLPendingSliceGuards.Write c s
  | _ => True
  end.

Lemma quiet c : clean c = true -> forall k s, Track k c s.
Proof.
  induction c as [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intros Good k s; cbn [clean] in Good; cbn [Track]; try exact I; try discriminate Good.
  - apply andb_true_iff in Good as [A B]. split; [exact (IHa A k s)|].
    intros t _. exact (IHb B k t).
  - apply andb_true_iff in Good as [A B]. exact (conj (IHa A k s) (IHb B k s)).
  - exists (fun _ => True). split; [exact I|]. split; [intros n u v _ _;exact I|].
    intros n u _. exact (IH Good n u).
Qed.

Definition helpers f := existsb (String.eqb f)
  ["level_get";"lsp_find";"num_end";"pre_num_end";"skip_digits";"pre_skip_digits";
   "read_nat";"pre_read_nat";"dec_chunk";"pre_dec_chunk";"nat_mad";"utf8_put";
   "esc_one";"pre_esc_one";"esc_sur";"pre_esc_sur";"hex3";"pre_hex3";"hex4";"pre_hex4";
   "hex_val";"byte_in";"pre_byte_in"].
Lemma closed : ControlClosed (W 0) helpers P.
Proof. apply control_program_closed. vm_compute. reflexivity. Qed.

(** The bound is only used if the pool is small at the publication
    site. Pull that fact back through each normal prefix by post_sizes. *)
Definition Held r i s :=
  locals s 2 = poolTop (heap s) /\
  locals s r = poolTier (locals s 2) /\ locals s i = poolIndex (locals s 2) /\
  (PoolSmall (heap s) -> PoolRoom (heap s) (locals s 2) (locals s 3)).
Definition aside r i c :=
  controlSafeb (W 0) helpers c && unwritten 2 c && unwritten r c && unwritten i c.
Definition fixed r i c := aside r i c && unwritten 3 c.
Local Opaque AguaCheckerSourceProgram W U exec invoke add sub set64.

Lemma advance k r i c s t :
  aside r i c = true ->
  Held r i s ->
  step P (exec P k) c s = Ok (Normal,t) ->
  (PoolSmall (heap s) -> PoolRoom (heap s) (locals s 2) (locals s 3) ->
     PoolRoom (heap s) (locals s 2) (locals t 3)) ->
  Held r i t.
Proof.
  unfold aside. intros Check (Top & Tag & Index & Room) Run Next.
  apply andb_true_iff in Check as [A Off]. apply andb_true_iff in A as [B Tier].
  apply andb_true_iff in B as [Safe Base].
  pose proof (@fsound_stepExec P k c s AguaLBce.empty Normal t Run (holds_empty s)) as Post.
  pose proof (proj2 (post_sizes Post)) as Sizes.
  assert (Same : poolTop (heap t) = poolTop (heap s)).
  { rewrite <- exec_unroll in Run.
    exact (exec_control_preserved _ _ _ _ closed c s Normal t Safe Run). }
  unfold Held. rewrite Same,(post_locals Post _ (outside _ _ Base)),
    (post_locals Post _ (outside _ _ Tier)),(post_locals Post _ (outside _ _ Off)).
  split; [exact Top|]. split; [exact Tag|]. split; [exact Index|].
  unfold PoolSmall,PoolRoom. rewrite !Sizes. intro Small. exact (Next Small (Room Small)).
Qed.

Lemma unchanged r i c : fixed r i c = true -> Keeps (Held r i) c.
Proof.
  unfold fixed. intros Good k s t Start Run.
  apply andb_true_iff in Good as [Safe Count].
  apply (advance k r i c s t Safe Start Run). intros _ Bound.
  pose proof (@fsound_stepExec P k c s AguaLBce.empty Normal t Run (holds_empty s)) as Post.
  now rewrite (post_locals Post _ (outside _ _ Count)).
Qed.

Lemma seq_normal k a b s t :
  step P (exec P k) (Seq a b) s = Ok (Normal,t) ->
  exists u, step P (exec P k) a s = Ok (Normal,u) /\
    step P (exec P k) b u = Ok (Normal,t).
Proof.
  intro Run. cbn [step] in Run.
  destruct (bind_ok Run) as [[sig u] [Left Right]]. destruct sig; try discriminate Right.
  exists u. split; assumption.
Qed.

Lemma normal_seq k a b s u t :
  step P (exec P k) a s = Ok (Normal,u) ->
  step P (exec P k) b u = Ok (Normal,t) ->
  step P (exec P k) (Seq a b) s = Ok (Normal,t).
Proof. intros Left Right. cbn [step]. rewrite Left. exact Right. Qed.

Lemma sequence Q a b : Keeps Q a -> Keeps Q b -> Keeps Q (Seq a b).
Proof.
  intros First Next k s t Start Run.
  destruct (seq_normal _ _ _ _ _ Run) as (u & Left & Right).
  exact (Next k u t (First k s u Start Left) Right).
Qed.

Lemma branch Q test a b : Keeps Q a -> Keeps Q b -> Keeps Q (Ite test a b).
Proof.
  intros Yes No k s t Start Run. cbn [step] in Run.
  destruct (bind_ok Run) as [v [_ Result]]. destruct v.
  - exact (Yes k s t Start Result).
  - exact (No k s t Start Result).
Qed.

Lemma loop Q test a :
  AguaLBce.hasBrk a = false -> Keeps Q a -> Keeps Q (While test a).
Proof.
  intros NoBreak Body k. induction k as [|k IH]; intros s t Start Run.
  all: cbn [step] in Run; destruct (bind_ok Run) as [v [_ Result]]; destruct v.
  all: try solve [change (Ok (Normal,s) = Ok (Normal,t)) in Result; injection Result as Eq; subst t; exact Start].
  all: destruct (bind_ok Result) as [[sig u] [One More]]; destruct sig; cbn [bind] in More.
  - rewrite exec_zero in More. discriminate More.
  - pose proof (post_break (@fsound_stepExec P O a s AguaLBce.empty Broke u
      One (holds_empty s)) eq_refl) as Bad. rewrite NoBreak in Bad. discriminate.
  - discriminate More.
  - rewrite exec_unroll in More. exact (IH u t (Body _ s u Start One) More).
  - pose proof (post_break (@fsound_stepExec P (Datatypes.S k) a s AguaLBce.empty Broke u
      One (holds_empty s)) eq_refl) as Bad. rewrite NoBreak in Bad. discriminate.
  - discriminate More.
Qed.

Definition finish := Seq (reserve 2 3) (Return [Var 2;Var 3]).
Lemma publish k r i s : Held r i s -> Track k finish s.
Proof.
  intros (Top & _ & _ & Room). split; [|intros;exact I].
  intros b d x y Eq Base Count Cap. try unfold reserve in Eq.
  injection Eq as A B. subst b d. cbn [evalE] in Base,Count.
  injection Base as X. injection Count as Y. subst x y.
  split; [rewrite Top;reflexivity|exact (Room (proj1 Cap))].
Qed.

Definition setup r i tail :=
  Seq (Assign 2 (Ld64 1 (Const (W 0))))
  (Seq (Assign r (Binary BShr (Var 2) (Const (W 40))))
  (Seq (Assign i (Binary BAnd (Var 2) (Const (W 1099511627775))))
  (Seq (size_guard r i) tail))).
Lemma start k r i s tail :
  ((r = 8%nat /\ i = 9%nat) \/ (r = 9%nat /\ i = 10%nat)) ->
  locals s 3 = W 0 ->
  (forall t, Held r i t -> Track k tail t) -> Track k (setup r i tail) s.
Proof.
  intros Shape Empty Next. unfold setup. split; [exact I|]. intros a Read.
  rewrite (AguaLPendingSliceDirect.loaded _ 2 _ _ Read).
  split; [exact I|]. intros b SetTier. cbn [step evalE bind] in SetTier. injection SetTier as B. subst b.
  split; [exact I|]. intros c SetIndex. cbn [step evalE bind] in SetIndex. injection SetIndex as C. subst c.
  split; [apply quiet;reflexivity|]. intros d Guard. try unfold size_guard in Guard.
  destruct (eligible _ _ _ _ Guard) as [Eq Test]. subst d. apply Next.
  destruct Shape as [[-> ->]|[-> ->]].
  all: split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; intros _.
  all: change (Ok (U (len64 (heap s) (tierA 0 (poolTier (poolTop (heap s)))))
                       <? U (poolIndex (poolTop (heap s)))) = Ok false) in Test;
    injection Test as Bound; apply Z.ltb_ge in Bound.
  all: change (PoolRoom (heap s) (poolTop (heap s)) (locals s 3)); unfold PoolRoom;
    rewrite Empty,zero_unsigned;
    pose proof (observed_length_le (tierA 0 (poolTier (poolTop (heap s)))) (heap s)); lia.
Qed.

Lemma through k r i c tail s :
  clean c = true -> Keeps (Held r i) c ->
  (forall t, Held r i t -> Track k tail t) ->
  Held r i s -> Track k (Seq c tail) s.
Proof.
  intros Clean Keep Next Start. split; [exact (quiet _ Clean _ _)|].
  intros t Run. exact (Next t (Keep _ s t Start Run)).
Qed.
Lemma past k r i c tail s :
  clean c = true -> fixed r i c = true ->
  (forall t, Held r i t -> Track k tail t) ->
  Held r i s -> Track k (Seq c tail) s.
Proof. intros Clean Check. exact (through _ _ _ _ _ _ Clean (unchanged _ _ _ Check)). Qed.

(** Both the list and the decimal parser increase the count only after
    a successful checked store to the selected array. *)
Definition push r i j :=
  Seq (St64T 0 (Var r) (Binary BAdd (Var i) (Var 3)) (Var j))
      (Assign 3 (Binary BAdd (Var 3) (Const (W 1)))).
Lemma pushed r i j :
  aside r i (push r i j) = true -> Keeps (Held r i) (push r i j).
Proof.
  intros Safe k s t Start Run. apply (advance k r i _ s t Safe Start Run).
  intros Small Room. destruct Start as (_ & Tier & Index & _).
  cbn [push step evalE bind] in Run.
  change (evalBin BAdd (locals s i) (locals s 3)) with (add (locals s i) (locals s 3)) in Run.
  destruct (bound (add (locals s i) (locals s 3)) (words (heap s) (tierA 0 (locals s r))))
    eqn:Store; [|discriminate Run].
  cbn [bind step evalE] in Run. injection Run as End. subst t.
  change (PoolRoom (heap s) (locals s 2) (add (locals s 3) (W 1))).
  unfold bound in Store. apply Z.ltb_lt in Store. rewrite Tier,Index in Store.
  pose proof (pool_room_small _ _ _ Small Room) as Fit.
  pose proof (pool_index_bound (locals s 2)). pose proof (U_range (locals s 3)).
  rewrite add_unsigned,Z.mod_small in Store by (unfold wordModulus;lia).
  unfold PoolRoom. rewrite add_unsigned,one_unsigned,Z.mod_small by (unfold wordModulus;lia). lia.
Qed.
End AguaLPendingSliceCount.
Print Assumptions AguaLPendingSliceCount.closed AguaLPendingSliceCount.advance
  AguaLPendingSliceCount.start AguaLPendingSliceCount.loop AguaLPendingSliceCount.pushed.
