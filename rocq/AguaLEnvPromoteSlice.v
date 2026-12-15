(** Promotion appends a fresh EREC slice. The source and destination
    addresses advance in the generated program's order. Each element call
    reads the current heap and returns the word stored by that iteration. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory
  AguaLArenaSlots AguaLArenaHandle AguaLArenaPromotionList AguaLArenaPromotionSlice
  AguaLDlpCopyWords AguaLErecAllocMeaning AguaLErecPreserved AguaLErecWritePrefix
  AguaLErecStoredFields AguaLErecParameterWords AguaLEnvRec AguaLEnvRecReadback
  AguaLEnvRecCi AguaLEnvPromoteFrame AguaCheckerErecAlloc AguaCheckerSourceProgram
  AguaCheckerSourcePart042.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaSlots
  AguaLArenaHandle AguaLArenaPromotionList AguaLArenaPromotionSlice
  AguaLDlpCopyWords AguaLErecAllocMeaning AguaLErecStoredFields
  AguaLEnvRec AguaLEnvRecReadback.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLEnvPromoteSlice.

Lemma slice_code :
  lookup AguaCheckerSourceProgram "promote_slice" = Some AguaCheckerSourceFn1356.
Proof. reflexivity. Qed.
Lemma list_code k :
  lookup AguaCheckerSourceProgram (listName k) = Some (listDecl k).
Proof. destruct k; reflexivity. Qed.
Lemma element_member k : AguaLEnvPromoteFrame.allowed (elementName k) = true.
Proof. destruct k; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram U W run invoke exec add sub bound ld64.

Inductive Writes k f : nat -> mem -> word -> word -> word -> mem -> list word -> Prop :=
| empty fuel m o len q : X64Words.eqb len (W 0) = true ->
    Writes k f (Datatypes.S fuel) m o len q m []
| more fuel m o len q x vs after final tail :
    X64Words.eqb len (W 0) = false ->
    ld64 m (tier0 136) o = Ok x ->
    run AguaCheckerSourceProgram fuel (elementName k) [f;x] m = Ok (vs,after) ->
    bound q (words after (tier0 136)) = true ->
    Writes k f fuel (set64 after (tier0 136) q (hd (W 0) vs))
      (add o (W 1)) (sub len (W 1)) (add q (W 1)) final tail ->
    Writes k f (Datatypes.S fuel) m o len q final (hd (W 0) vs :: tail).

Lemma realized k f fuel m o len q final :
  promoteList AguaCheckerSourceProgram k fuel m f o len q = Ok final ->
  exists ws, Writes k f fuel m o len q final ws.
Proof.
  revert m o len q. induction fuel as [|fuel IH]; intros m o len q Run; [discriminate|].
  cbn [promoteList] in Run. destruct (X64Words.eqb len (W 0)) eqn:Empty.
  - injection Run as Eq. subst final. exists []. apply empty. exact Empty.
  - destruct (ld64 m (tier0 136) o) as [x|err] eqn:Read;
      cbn [bind] in Run; [|discriminate].
    destruct (run AguaCheckerSourceProgram fuel (elementName k) [f;x] m)
      as [[vs after]|err] eqn:Call; cbn [bind] in Run; [|discriminate].
    destruct (bound q (words after (tier0 136))) eqn:Room; [|discriminate].
    destruct (IH _ _ _ _ Run) as [ws Tail]. exists (hd (W 0) vs :: ws).
    exact (more k f fuel m o len q x vs after final ws Empty Read Call Room Tail).
Qed.

Lemma element k fuel args m vs after :
  run AguaCheckerSourceProgram fuel (elementName k) args m = Ok (vs,after) ->
  AguaLErecPreserved.ErecPreserved m after.
Proof.
  intro Run.
  assert (Call : invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    (elementName k) args (State m (localsInit [])) = Ok (vs,State after (localsInit []))).
  { rewrite invoke_from_run. cbn [heap locals]. rewrite Run. reflexivity. }
  exact (AguaLEnvPromoteFrame.frame _ _ _ _ _ _ (element_member k) Call).
Qed.

Lemma same_array m n q w :
  words m (tier0 136) = words n (tier0 136) ->
  words (set64 m (tier0 136) q w) (tier0 136) = words (set64 n (tier0 136) q w) (tier0 136).
Proof. intro Eq. unfold set64. cbn [words]. rewrite Eq. reflexivity. Qed.

Local Opaque set64.

Lemma same_writes ws m n q :
  words m (tier0 136) = words n (tier0 136) ->
  words (writeWords m q ws) (tier0 136) = words (writeWords n q ws) (tier0 136).
Proof.
  revert m n q. induction ws as [|w ws IH]; intros m n q Eq; [exact Eq|].
  cbn [writeWords]. apply IH, same_array, Eq.
Qed.

Lemma write_size ws m q :
  List.length (words (writeWords m q ws) (tier0 136)) = List.length (words m (tier0 136)).
Proof.
  revert m q. induction ws as [|w ws IH]; intros m q; [reflexivity|].
  cbn [writeWords]. rewrite IH, size_set64. reflexivity.
Qed.

Lemma footprint k f fuel m o len q final ws :
  Writes k f fuel m o len q final ws ->
  List.length ws = Z.to_nat (U len) /\
  readWord final (tier0 1) (W 129) = readWord m (tier0 1) (W 129) /\
  words final (tier0 136) = words (writeWords m q ws) (tier0 136).
Proof.
  intro Walk. induction Walk as
    [fuel m o len q Empty|fuel m o len q x vs after final tail Nonzero Read Call Room Walk IH].
  - apply X64Words.eqb_spec in Empty. rewrite Empty, zero_unsigned. repeat split; reflexivity.
  - destruct (element _ _ _ _ _ _ Call) as [Pool Top].
    destruct IH as (Length & Header & Array). split.
    + cbn [List.length]. rewrite Length, (decrement len Nonzero). reflexivity.
    + split.
      * rewrite Header, read_word_set64_other by discriminate. exact Top.
      * rewrite Array. cbn [writeWords]. apply same_writes, same_array, Pool.
Qed.

Lemma indexed final m q len ws :
  List.length ws = Z.to_nat (U len) ->
  U (readWord final (tier0 1) (W 129)) = U q + U len ->
  U q + U len <= Z.of_nat (List.length (words m (tier0 136))) ->
  words final (tier0 136) = words (writeWords m q ws) (tier0 136) ->
  map (fun j => nth_error (active final) (Z.to_nat (U q) + j)) (seq 0 (Z.to_nat (U len))) =
    map (@Some word) ws.
Proof.
  intros Length Top Room Array.
  pose proof (U_range len). pose proof (U_range q).
  pose proof (U_range (readWord final (tier0 1) (W 129))).
  assert (Written : recordWords final q (Z.to_nat (U len)) = ws).
  { rewrite <- Length. unfold recordWords, readWord. rewrite Array.
    apply (AguaLErecParameterWords.written_slice ws m q); rewrite Length, Z2Nat.id by lia; lia. }
  assert (After : U q + U len <= Z.of_nat (List.length (words final (tier0 136)))).
  { rewrite Array, write_size. exact Room. }
  rewrite <- Written. unfold recordWords. rewrite map_map. apply map_ext_in.
  intros j Member. apply in_seq in Member.
  assert (Addr : U (add q (W (Z.of_nat j))) = U q + Z.of_nat j).
  { apply (AguaLErecStoredFields.address q (U len)); lia. }
  replace (Z.to_nat (U q) + j)%nat with (Z.to_nat (U (add q (W (Z.of_nat j))))) by lia.
  apply present; lia.
Qed.

Definition Slice fuel tag f o len m values final :=
  exists k q middle ws,
    fuel = Datatypes.S k /\ values = [q] /\
    Outcome m len q middle /\
    Writes (sliceKind tag) f k middle o len q final ws /\
    List.length ws = Z.to_nat (U len) /\
    U (readWord final (tier0 1) (W 129)) = U q + U len /\
    map (fun j => nth_error (active final) (Z.to_nat (U q) + j)) (seq 0 (Z.to_nat (U len))) =
      map (@Some word) ws.

Theorem invocation fuel tag f o len s values t :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "promote_slice" [tag;f;o;len] s = Ok (values,t) ->
  ArrExt (active (heap s)) (active (heap t)) /\
  Slice fuel tag f o len (heap s) values (heap t).
Proof.
  intros Small Call.
  destruct (promote_slice_success AguaCheckerSourceProgram fuel s tag f o len values t
    slice_code checker_erec_alloc_lookup (list_code _) Small Call)
    as (_ & k & q & middle & Fuel & Values & _ & _ & Alloc & _ & Run).
  destruct (realized _ _ _ _ _ _ _ _ Run) as [ws Walk].
  destruct (footprint _ _ _ _ _ _ _ _ _ Walk) as (Length & Top & Array).
  pose proof Alloc as Info.
  destruct Info as (Base & _ & Room & Increment & Pool & _).
  assert (Final : words (heap t) (tier0 136) = words (writeWords (heap s) q ws) (tier0 136)).
  { rewrite Array. apply same_writes, Pool. }
  rewrite <- Top in Increment.
  pose proof (U_range len). pose proof (U_range (readWord (heap t) (tier0 1) (W 129))).
  split.
  - assert (After : U q + U len <= Z.of_nat (List.length (words (heap t) (tier0 136)))).
    { rewrite Final, write_size. exact Room. }
    apply (extend (heap s) (heap t) q Base ltac:(lia) ltac:(lia) ltac:(lia)).
    intros query Earlier.
    transitivity (readWord (writeWords (heap s) q ws) (tier0 136) query).
    + unfold readWord. rewrite Final. reflexivity.
    + apply AguaLErecWritePrefix.earlier; [rewrite Length, Z2Nat.id by lia; lia|exact Earlier].
  - exists k,q,(heap middle),ws.
    exact (conj Fuel (conj Values (conj Alloc (conj Walk (conj Length (conj Increment
      (indexed (heap t) (heap s) q len ws Length Increment Room Final))))))).
Qed.

End AguaLEnvPromoteSlice.
