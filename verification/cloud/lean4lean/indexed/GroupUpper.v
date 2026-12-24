(** A successful probe recovers one bit shared by a whole group.
    Spend the remaining calls on that group's unknown suffix. A full
    round of misses fixes this bit to zero for every surviving prefix. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Declarations.
From Joint Require Import PrefixMatchAlias ShapeHistoryWords ShapeAudit ShapePad.
From Joint Require ShapeTwo ShapePadGame PairUpper GroupProbe.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

(** Once a prefix is known, each further trial learns one bit. *)
Fixpoint read_bits p r n z {struct n} : strategy n :=
  match n as m return strategy m with
  | 0 => finish z
  | S m =>
    match r with
    | 0 => PairUpper.keep p (S m) z
    | S s => ask opaque (hide p (z++repeat true (S s))) true (length z+11)
        (fun answer => read_bits p s m (z++[ShapeTwo.flag answer]))
    end
  end.

Lemma follow p z a xs : length xs <= 4 -> p+length xs <= 28 ->
  ShapeTwo.flag (reply_at p (z++a::xs) opaque (hide p (z++repeat true (S (length xs))))
      true (length z+11)) = a.
Proof.
  intros lim pad.
  pose proof (@GroupProbe.probe p (length z) (length xs) z (z++a::xs) lim pad eq_refl
    ltac:(rewrite length_app;cbn [length];lia)) as hit.
  destruct a.
  - apply PairUpper.flag_true,hit. eauto.
  - apply not_true_is_false. rewrite PairUpper.flag_true,hit.
    intros [ys eq]. apply app_inv_head in eq. discriminate.
Qed.

Lemma learned p n r z xs :
  r <= n -> r <= 4 -> p+r <= 28 -> length xs=r ->
  execute p (read_bits p r n z) (z++xs) = z++xs.
Proof.
  revert r z xs. induction n as [|n ih];intros r z xs room lim pad len.
  - destruct xs;[now rewrite app_nil_r|cbn [length] in len;lia].
  - destruct r as [|r].
    + destruct xs;[|discriminate]. cbn [read_bits]. rewrite PairUpper.retained,app_nil_r.
      reflexivity.
    + destruct xs as [|a xs];[discriminate|]. cbn [length] in len.
      injection len as <-. cbn [read_bits execute].
      rewrite follow by lia.
      replace (z++a::xs) with ((z++[a])++xs) by (now rewrite <-app_assoc).
      apply ih;lia.
Qed.

Fixpoint phase p r n (tail:strategy n) (ps:list (list bool)) : strategy (length ps+n) :=
  match ps as l return strategy (length l+n) with
  | [] => tail
  | z::zs => ask opaque (hide p (z++repeat true (S r))) true (length z+11)
      (fun answer => if ShapeTwo.flag answer
        then read_bits p r (length zs+n) (z++[true])
        else phase p r tail zs)
  end.

Lemma round_ok p k r n (tail:strategy n) ps w :
  r <= n -> r <= 4 -> p+r <= 28 -> length w=k+r+1 ->
  (forall z, In z ps -> length z=k) ->
  ((forall z xs, In z ps -> w <> z++true::xs) -> execute p tail w = w) ->
  execute p (phase p r tail ps) w = w.
Proof.
  intros room lim pad len. induction ps as [|z zs ih];intros sized last.
  - apply last. intros z xs empty. contradiction.
  - assert (sz : length z=k) by (apply sized;now left).
    pose proof (@GroupProbe.probe p (length z) r z w lim pad eq_refl ltac:(lia)) as hit.
    cbn [phase execute].
    destruct (ShapeTwo.flag (reply_at p w opaque (hide p (z++repeat true (S r)))
      true (length z+11))) eqn:ans.
    + apply PairUpper.flag_true,hit in ans as [xs ->].
      rewrite length_app in len. cbn [length] in len.
      replace (z++true::xs) with ((z++[true])++xs) by (now rewrite <-app_assoc).
      apply learned;lia.
    + apply ih;[intros;apply sized;now right|]. intro misses. apply last.
      intros y ys [<-|rest] eq.
      * assert (yes : exists xs, w = z++true::xs) by eauto.
        apply hit,PairUpper.flag_true in yes. congruence.
      * now apply (misses y ys rest).
Qed.

Definition extend b (ps:list (list bool)) := map (fun z => z++[b]) ps.

Definition viable ps w := exists z xs:list bool, In z ps /\ w=z++xs.

Lemma last k ps w : length w=k+1 ->
  (forall z, In z ps -> length z=k) -> viable ps w ->
  In w (extend false ps ++ extend true ps).
Proof.
  intros len sized [z [xs [mem ->]]].
  rewrite length_app,(sized _ mem) in len.
  destruct xs as [|[] [|b xs]];cbn [length] in len;try lia;
    apply in_app_iff;unfold extend;[right|left];apply in_map_iff;exists z;auto.
Qed.

Lemma single p k ps : 0 < length ps ->
  (forall z:list bool, In z ps -> length z=k) ->
  exists t:strategy (2 * length ps - 1), forall w, length w=k+1 ->
    viable ps w -> execute p t w = w.
Proof.
  intros pos sized. pose proof (fun w (len:length w = k+1) => @last k ps w len sized) as all.
  assert (cnt : length (extend false ps ++ extend true ps) = 2 * length ps).
  { unfold extend. rewrite length_app,!length_map. lia. }
  destruct (extend false ps ++ extend true ps) as [|d ws];cbn [length] in cnt;[lia|].
  replace (2*length ps-1) with (length ws) by lia.
  exists (ShapePadGame.batch p (k+1) ws d). intros w len ok.
  refine (@ShapePadGame.found p (k+1) w ws d len _).
  destruct (all w len ok);[left;symmetry|right];assumption.
Qed.

Lemma narrow k r ps w : length w=k+S r+1 ->
  (forall z, In z ps -> length z=k) -> viable ps w ->
  (forall z xs, In z ps -> w <> z++true::xs) -> viable (extend false ps) w.
Proof.
  intros len sized [z [xs [mem eq]]] miss.
  rewrite eq,length_app,(sized _ mem) in len.
  destruct xs as [|[] xs].
  - cbn [length] in len. lia.
  - exfalso. exact (miss z xs mem eq).
  - exists (z++[false]),xs. split;[apply in_map_iff;exists z;auto|].
    now rewrite <-app_assoc.
Qed.

Theorem groups p r k ps : r <= 4 -> p+r <= 28 -> 0 < length ps ->
  (forall z:list bool, In z ps -> length z=k) ->
  exists t:strategy ((r+2) * length ps - 1), forall w,
    length w=k+r+1 -> viable ps w -> execute p t w = w.
Proof.
  revert k ps. induction r as [|r ih];intros k ps lim pad pos sized.
  - rewrite Nat.add_0_r. apply single;assumption.
  - assert (sz : length (extend false ps) = length ps) by (apply length_map).
    assert (next : forall z, In z (extend false ps) -> length z=S k).
    { intros z mem. apply in_map_iff in mem as [x [<- a]].
      rewrite length_app,(sized _ a). cbn [length]. lia. }
    specialize (ih (S k) (extend false ps) ltac:(lia) ltac:(lia) ltac:(lia) next).
    rewrite sz in ih. destruct ih as [t done].
    replace ((S r+2)*length ps-1) with (length ps+((r+2)*length ps-1)) by nia.
    exists (phase p (S r) t ps). intros w len ok.
    apply (@round_ok p k);try assumption;try nia.
    intro misses. apply done;[lia|].
    exact (@narrow k r ps w len sized ok misses).
Qed.

Theorem upper p k r : r <= 4 -> p+r <= 28 ->
  exists t:strategy ((r+2) * 2^k - 1), solves_at p (k+r+1) t.
Proof.
  intros lim pad. assert (nonempty : 0 < length (words k)).
  { rewrite ShapeHistoryWords.count. pose proof (Nat.pow_nonzero 2 k ltac:(lia)). lia. }
  pose proof (@groups p r k (words k) lim pad nonempty
    (fun z m => proj1 (ShapeHistoryWords.coverage k z) m)) as result.
  rewrite ShapeHistoryWords.count in result.
  destruct result as [t property]. exists t. intros w len. apply property;[assumption|].
  exists (firstn k w),(skipn k w). split;[|symmetry;apply firstn_skipn].
  apply ShapeHistoryWords.coverage. rewrite length_firstn. lia.
Qed.

Print Assumptions follow.
Print Assumptions learned.
Print Assumptions round_ok.
Print Assumptions last.
Print Assumptions single.
Print Assumptions narrow.
Print Assumptions groups.
Print Assumptions upper.
