(** Later reader inputs from the complete linked checker text.  The
    presize function crosses the boundary between blocks 337 and 338.
    Push has two disjoint slices, one in 279 and one in 280. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckModeBytes X64CheckAPinBytes X64PinLoopExit
  X64PresizeBodyBytes X64InternCallBytes X64InternEntryBytes
  X64RomNamesBytes X64RomNameBytes X64InternNanonBytes X64NanonFindBytes
  X64NanonPushBytes X64RomChildBytes X64RomParentBytes X64RomWordBytes
  X64LinkedBlocks X64CheckerGroup009 X64CheckerGroup022 X64CheckerGroup027
  X64CheckerGroup028 X64CheckerGroup033 X64CheckerGroup036
  AguaLCheckerImage X64ReaderChunks.
Import X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckModeBytes X64CheckAPinBytes X64PinLoopExit
  X64PresizeBodyBytes X64InternCallBytes X64InternEntryBytes
  X64RomNamesBytes X64RomNameBytes X64InternNanonBytes X64NanonFindBytes
  X64NanonPushBytes X64RomChildBytes X64RomParentBytes X64RomWordBytes
  X64LinkedBlocks AguaLCheckerImage X64ReaderChunks.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReaderLate.
Local Opaque checkerText.

Lemma adjacent m p xs ys :
  BytesAt m p xs -> BytesAt m (offset p (List.length xs)) ys ->
  BytesAt m p (xs ++ ys).
Proof.
  intros Left Right i x Cell.
  assert (Side : (i < List.length xs \/ List.length xs <= i)%nat) by lia.
  destruct Side as [Before|After].
  - apply Left. rewrite nth_error_app1 in Cell by lia. exact Cell.
  - rewrite nth_error_app2 in Cell by lia.
    pose proof (Right _ _ Cell) as Found. rewrite offset_add in Found.
    replace (List.length xs + (i - List.length xs))%nat with i in Found by lia.
    exact Found.
Qed.

Lemma presize_blocks b m :
  BytesAt m (W (1500476+b)) checkerText ->
  BytesAt m (W (2380646+b))
    (blockBytes X64CheckerBytes0337.linkedBlock ++
     blockBytes X64CheckerBytes0338.linkedBlock).
Proof.
  intro Loaded.
  refine (adjacent _ _ _ _ (chunk_0337 b m Loaded) _).
  assert (Size : List.length (blockBytes X64CheckerBytes0337.linkedBlock) = 2260%nat).
  { change (List.length (List.concat X64CheckerBytes0337.rows) = 2260%nat).
    vm_compute. reflexivity. }
  assert (Next : offset (W (2380646+b)) 2260 = W (2382906+b)).
  { unfold offset. rewrite U_W, W_add_mod. f_equal.
    change (2380646 + b + 2260 = 2382906 + b). lia. }
  rewrite Size, Next. exact (chunk_0338 b m Loaded).
Qed.

Lemma portion (i width : nat) q {m p xs ys} :
  BytesAt m p xs -> firstn width (skipn i xs) = ys ->
  offset p i = q -> BytesAt m q ys.
Proof.
  intros Loaded Piece Address.
  pose proof (subpiece_loaded _ _ _ i width Loaded) as Found.
  rewrite Piece, Address in Found. exact Found.
Qed.

Lemma total_image b m :
  BytesAt m (W (1500476+b)) checkerText -> TotalImage b m.
Proof.
  intro Loaded.
  refine (portion 1747 804 (presizePC b) (presize_blocks b m Loaded) _ _).
  - change (firstn 804 (skipn 1747
      (List.concat X64CheckerBytes0337.rows ++ List.concat X64CheckerBytes0338.rows))
      = map B fullPresizeBytes).
    vm_compute. reflexivity.
  - unfold presizePC, offset. rewrite U_W, W_add_mod. f_equal.
    change (2380646 + b + 1747 = b + 2382393). lia.
Qed.

Lemma intern_image b m :
  BytesAt m (W (1500476+b)) checkerText -> InternImage b m.
Proof.
  intro Loaded.
  refine (portion 2026 20 (afterPresizeCall b) (chunk_0099 b m Loaded) _ _).
  - change (firstn 20 (skipn 2026 (List.concat X64CheckerBytes0099.rows)) =
      map B internCallBytes).
    vm_compute. reflexivity.
  - unfold afterPresizeCall. rewrite pin_address. unfold offset.
    rewrite U_W, W_add_mod. f_equal.
    change (1842600 + b + 2026 = b + 1844449 + 177). lia.
Qed.

Lemma intern_entry_image b m :
  BytesAt m (W (1500476+b)) checkerText -> InternEntryImage b m.
Proof.
  intro Loaded.
  refine (portion 779 71 (internPC b) (chunk_0223 b m Loaded) _ _).
  - change (firstn 71 (skipn 779 (List.concat X64CheckerBytes0223.rows)) =
      map B internEntryBytes).
    vm_compute. reflexivity.
  - unfold internPC, offset. rewrite U_W, W_add_mod. f_equal.
    change (2124477 + b + 779 = b + 2125256). lia.
Qed.

Lemma rom_names_image b m :
  BytesAt m (W (1500476+b)) checkerText -> RomNamesImage b m.
Proof.
  intro Loaded.
  refine (portion 993 166 (romNamesPC b) (chunk_0362 b m Loaded) _ _).
  - change (firstn 166 (skipn 993 (List.concat X64CheckerBytes0362.rows)) =
      map B romNamesBytes).
    vm_compute. reflexivity.
  - unfold romNamesPC, offset. rewrite U_W, W_add_mod. f_equal.
    change (2436435 + b + 993 = b + 2437428). lia.
Qed.

Lemma rom_name_image b m :
  BytesAt m (W (1500476+b)) checkerText -> RomNameImage b m.
Proof.
  intro Loaded.
  refine (portion 40 148 (romNamePC b) (chunk_0362 b m Loaded) _ _).
  - change (firstn 148 (skipn 40 (List.concat X64CheckerBytes0362.rows)) =
      map B romNameBytes).
    vm_compute. reflexivity.
  - unfold romNamePC, offset. rewrite U_W, W_add_mod. f_equal.
    change (2436435 + b + 40 = b + 2436475). lia.
Qed.

Lemma intern_nanon_image b m :
  BytesAt m (W (1500476+b)) checkerText -> InternNanonImage b m.
Proof.
  intro Loaded.
  refine (portion 528 305 (anonPC b) (chunk_0222 b m Loaded) _ _).
  - change (firstn 305 (skipn 528 (List.concat X64CheckerBytes0222.rows)) =
      map B internNanonBytes).
    vm_compute. reflexivity.
  - unfold anonPC, offset. rewrite U_W, W_add_mod. f_equal.
    change (2122216 + b + 528 = b + 2122744). lia.
Qed.

Lemma nanon_find_image b m :
  BytesAt m (W (1500476+b)) checkerText -> NanonFindImage b m.
Proof.
  intro Loaded.
  refine (portion 684 351 (nanonFindPC b) (chunk_0279 b m Loaded) _ _).
  - change (firstn 351 (skipn 684 (List.concat X64CheckerBytes0279.rows)) =
      map B nanonFindBytes).
    vm_compute. reflexivity.
  - unfold nanonFindPC, offset. rewrite U_W, W_add_mod. f_equal.
    change (2248797 + b + 684 = b + 2249481). lia.
Qed.

Lemma push_image b m :
  BytesAt m (W (1500476+b)) checkerText -> PushImage b m.
Proof.
  intro Loaded. split.
  - refine (portion 1035 363 (nanonPushPC b) (chunk_0279 b m Loaded) _ _).
    + change (firstn 363 (skipn 1035 (List.concat X64CheckerBytes0279.rows)) =
        map B X64NanonPushBytes.front).
      vm_compute. reflexivity.
    + unfold nanonPushPC, offset. rewrite U_W, W_add_mod. f_equal.
      change (2248797 + b + 1035 = b + 2249832). lia.
  - refine (portion 1522 22 (pushPC b 2871) (chunk_0280 b m Loaded) _ _).
    + change (firstn 22 (skipn 1522 (List.concat X64CheckerBytes0280.rows)) =
        map B X64NanonPushBytes.tail).
      vm_compute. reflexivity.
    + rewrite X64NanonPushBytes.pc_address. unfold offset.
      rewrite U_W, W_add_mod. f_equal.
      change (2251181 + b + 1522 = b + 2249832 + 2871). lia.
Qed.

Lemma child_tail_image b m :
  BytesAt m (W (1500476+b)) checkerText -> ChildTail b m.
Proof.
  intro Loaded.
  refine (portion 988 5 (romNameOffset b 948) (chunk_0362 b m Loaded) _ _).
  - change (firstn 5 (skipn 988 (List.concat X64CheckerBytes0362.rows)) =
      map B childTail).
    vm_compute. reflexivity.
  - rewrite rom_name_address. unfold offset. rewrite U_W, W_add_mod. f_equal.
    change (2436435 + b + 988 = b + 2436475 + 948). lia.
Qed.

Lemma parent_image b m :
  BytesAt m (W (1500476+b)) checkerText -> ParentImage b m.
Proof.
  intro Loaded.
  refine (portion 188 54 (afterParentCall b) (chunk_0362 b m Loaded) _ _).
  - change (firstn 54 (skipn 188 (List.concat X64CheckerBytes0362.rows)) =
      map B parentBytes).
    vm_compute. reflexivity.
  - unfold afterParentCall. rewrite rom_name_address. unfold offset.
    rewrite U_W, W_add_mod. f_equal.
    change (2436435 + b + 188 = b + 2436475 + 148). lia.
Qed.

Lemma word_image b m :
  BytesAt m (W (1500476+b)) checkerText -> WordImage b m.
Proof.
  intro Loaded.
  refine (portion 249 70 (romNameOffset b 209) (chunk_0362 b m Loaded) _ _).
  - change (firstn 70 (skipn 249 (List.concat X64CheckerBytes0362.rows)) =
      map B wordBytes).
    vm_compute. reflexivity.
  - rewrite rom_name_address. unfold offset. rewrite U_W, W_add_mod. f_equal.
    change (2436435 + b + 249 = b + 2436475 + 209). lia.
Qed.

Theorem late_images b m :
  BytesAt m (W (1500476+b)) checkerText ->
  TotalImage b m /\ InternImage b m /\ InternEntryImage b m /\
  RomNamesImage b m /\ RomNameImage b m /\ InternNanonImage b m /\
  NanonFindImage b m /\ PushImage b m /\ ChildTail b m /\
  ParentImage b m /\ WordImage b m.
Proof.
  intro Loaded.
  split; [exact (total_image b m Loaded)|].
  split; [exact (intern_image b m Loaded)|].
  split; [exact (intern_entry_image b m Loaded)|].
  split; [exact (rom_names_image b m Loaded)|].
  split; [exact (rom_name_image b m Loaded)|].
  split; [exact (intern_nanon_image b m Loaded)|].
  split; [exact (nanon_find_image b m Loaded)|].
  split; [exact (push_image b m Loaded)|].
  split; [exact (child_tail_image b m Loaded)|].
  exact (conj (parent_image b m Loaded) (word_image b m Loaded)).
Qed.

End X64ReaderLate.
