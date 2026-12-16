(** Persistent slice provenance is stable under every append:
    old active rows retain both fields, a newly active row is the
    supplied pair, and the other two record families are untouched. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLProtectedArray
  AguaLProtectedControlCell AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendFields
  AguaLArenaAppendReads AguaLArenaAppendRecordRoom AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLProtectedArray
  AguaLProtectedControlCell AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendFields
  AguaLArenaAppendReads AguaLArenaAppendRecordRoom.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceRows.
Local Notation P := AguaCheckerSourceProgram.
Inductive Form := Lit | Nstr | Ls.
Lemma form_dec (f g : Form) : {f = g} + {f <> g}.
Proof. decide equality. Qed.
Definition family f := match f with Lit => CLit | Nstr => CStr | Ls => CLevels end.
Definition layout f := constructorSchema (family f).
Definition startCol f := match f with Ls => W 0 | _ => W 1 end.
Definition sizeCol f := match f with Ls => W 1 | _ => W 2 end.
Definition Pick m f i o n :=
  U i < U (count (layout f) m (W 0)) /\
  field (layout f) m (W 0) i (startCol f) = o /\
  field (layout f) m (W 0) i (sizeCol f) = n.
Definition Stable m t := forall f,
  count (layout f) t (W 0) = count (layout f) m (W 0) /\
  words t (tierA (recordArray (layout f)) (W 0)) =
  words m (tierA (recordArray (layout f)) (W 0)).
Definition fixed f c :=
  arraySafeb (recordArray (layout f)) (fun _ => false) c &&
  controlSafeb (countAddress (layout f)) (fun _ => false) c.
Definition simple c := fixed Lit c && fixed Nstr c && fixed Ls c.
Lemma standard k c s r t :
  simple c = true -> step P (exec P k) c s = Ok (r,t) -> Stable (heap s) (heap t).
Proof.
  intros Safe Run f. unfold simple in Safe.
  apply andb_true_iff in Safe as [Both C]. apply andb_true_iff in Both as [A B].
  assert (F : fixed f c = true) by (destruct f; assumption).
  unfold fixed in F. apply andb_true_iff in F as [Arr Ctl].
  split.
  - unfold count. rewrite !add_zero.
    exact (exec_control_preserved (countAddress (layout f)) (fun _ => false) P (Datatypes.S k)
      ltac:(intros fn fd Impossible;discriminate) c s r t Ctl Run).
  - exact (exec_array_preserved (recordArray (layout f)) (fun _ => false) P (Datatypes.S k)
      ltac:(intros fn fd Impossible;discriminate) c s r t Arr Run
      (tierA (recordArray (layout f)) (W 0)) eq_refl).
Qed.
Section Provenance.
Variable mark : Form -> word -> word -> word -> Prop.
Definition Good m := forall f i o n, Pick m f i o n -> mark f i o n.
Lemma transfer m t : Stable m t -> Good m -> Good t.
Proof.
  intros Frame Before f i o n [Live [Start Size]]. destruct (Frame f) as [C A].
  rewrite C in Live. unfold field,readWord in Start,Size. rewrite A in Start,Size.
  exact (Before _ _ _ _ (conj Live (conj Start Size))).
Qed.
Lemma kept m f u vs j hash g i o n :
  (u = W 0 \/ u = W 1) -> (u = W 1 \/ f <> g) ->
  Pick (appendRecord (layout f) m u vs j (count (layout f) m u) hash) g i o n ->
  Pick m g i o n.
Proof.
  intros Tier Different [Live [Start Size]].
  assert (T : U u < 2) by (destruct Tier as [ -> | -> ];reflexivity).
  assert (C : X64Words.eqb (add (countAddress (layout f)) u)
      (add (countAddress (layout g)) (W 0)) = false).
  { destruct Tier as [Zero|One];subst u;destruct f,g;try reflexivity;
      destruct Different as [Bad|Bad];first [discriminate Bad | exfalso;apply Bad;reflexivity]. }
  unfold count at 1 in Live.
  rewrite (append_control (layout f) m u vs j (count (layout f) m u) hash
    (add (countAddress (layout g)) (W 0)) (constructor_schema_wf (family f)) T),C in Live.
  split; [exact Live|].
  assert (D : tierA (recordArray (layout g)) (W 0) <> tierA (recordArray (layout f)) u).
  { intro Same. destruct Different as [High|Apart].
    - subst u. apply (f_equal AguaL.hi) in Same. change (false = true) in Same. discriminate Same.
    - apply (f_equal arr) in Same.
      change (recordArray (layout g) = recordArray (layout f)) in Same.
      apply Apart. destruct f,g;first [reflexivity | discriminate Same]. }
  assert (Slot : tierA (recordArray (layout g)) (W 0) <> tierA (slotArray (layout f)) u).
  { intro Same. apply (f_equal arr) in Same.
    change (recordArray (layout g) = slotArray (layout f)) in Same.
    destruct f,g;discriminate Same. }
  assert (Ctl : tierA (recordArray (layout g)) (W 0) <> tier0 1).
  { intro Same. apply (f_equal arr) in Same.
    change (recordArray (layout g) = 1%nat) in Same. destruct g;discriminate Same. }
  unfold field,readWord in Start,Size.
  rewrite (append_array_frame (layout f) m u vs j (count (layout f) m u) hash _ D Slot Ctl) in Start,Size.
  exact (conj Start Size).
Qed.
Lemma upper i c (flag : bool) :
  U c < 67108864 -> U i < U (if flag then add c (W 1) else c) -> U i <= U c.
Proof.
  intros Cap Live. destruct flag; cbn [andb] in Live; [|lia].
  rewrite add_unsigned in Live. change (U (W 1)) with 1 in Live.
  rewrite Z.mod_small in Live by (pose proof (U_range c); unfold wordModulus;lia).
  lia.
Qed.
(* Either count outcome gives the same upper bound. Use the entire
   control test as a parameter and transport the word before applying U. *)
Lemma upper_from_control i c after (flag : bool) :
  U c < 67108864 -> U i < U after ->
  after = (if flag then add c (W 1) else c) ->
  U i <= U c.
Proof.
  intros Cap Live After. subst after. exact (upper i c flag Cap Live).
Qed.
Lemma active m f vs j hash i :
  U (count (layout f) m (W 0)) < 67108864 ->
  U i < U (count (layout f)
    (appendRecord (layout f) m (W 0) vs j (count (layout f) m (W 0)) hash) (W 0)) ->
  U i <= U (count (layout f) m (W 0)).
Proof.
  unfold count. intros Cap Live.
  exact (upper_from_control i _ _ _ Cap Live
    (append_control (layout f) m (W 0) vs j
      (readWord m (tier0 1) (add (countAddress (layout f)) (W 0))) hash
      (add (countAddress (layout f)) (W 0)) (constructor_schema_wf (family f)) eq_refl)).
Qed.
Lemma older i c : U c < 67108864 -> U i <= U c -> U i <> U c ->
  U c < 1073741824 /\ U i < 1073741824 /\ U i < U c /\ i <> c.
Proof. intros Cap Upper Different. repeat split;first [lia|congruence]. Qed.
Lemma append m f u vs j hash :
  (u = W 0 \/ u = W 1) -> PushRoom (layout f) m u ->
  Z.of_nat (List.length vs) = U (recordWidth (layout f)) ->
  (u = W 0 -> mark f (count (layout f) m (W 0))
    (getD (W 0) vs (U (startCol f))) (getD (W 0) vs (U (sizeCol f)))) ->
  Good m -> Good (appendRecord (layout f) m u vs j (count (layout f) m u) hash).
Proof.
  intros Tier Room Len Fresh Before g i o n Row.
  destruct Tier as [Zero|One].
  2: exact (Before _ _ _ _ (kept m f _ vs j hash g i o n (or_intror One) (or_introl One) Row)).
  subst u. destruct (form_dec f g) as [Same|Other].
  2: exact (Before _ _ _ _ (kept m f _ vs j hash g i o n (or_introl eq_refl) (or_intror Other) Row)).
  subst g. destruct Row as [Live [Start Size]].
  assert (Cap : U (count (layout f) m (W 0)) < 67108864) by (destruct f;exact (proj1 Room)).
  pose proof (active m f vs j hash i Cap Live) as Upper.
  assert (StartBound : U (startCol f) < U (recordWidth (layout f))) by (destruct f;reflexivity).
  assert (SizeBound : U (sizeCol f) < U (recordWidth (layout f))) by (destruct f;reflexivity).
  destruct (Z.eq_dec (U i) (U (count (layout f) m (W 0)))) as [Same|Other].
  - apply U_injective in Same. subst i.
    rewrite (append_complete_field (layout f) m (W 0) vs j hash _ (constructor_schema_wf (family f)) Room
      StartBound Len) in Start.
    rewrite (append_complete_field (layout f) m (W 0) vs j hash _ (constructor_schema_wf (family f)) Room
      SizeBound Len) in Size.
    rewrite <- Start, <- Size. exact (Fresh eq_refl).
  - destruct (older _ _ Cap Upper Other) as (CapC & CapI & Less & Apart).
    assert (Old : forall col, U col < U (recordWidth (layout f)) ->
        field (layout f) (appendRecord (layout f) m (W 0) vs j (count (layout f) m (W 0)) hash)
          (W 0) i col = field (layout f) m (W 0) i col).
    { intros col Small. apply append_field_old.
      - exact (constructor_schema_wf (family f)).
      - reflexivity.
      - reflexivity.
      - exact CapC.
      - exact CapI.
      - exact Small.
      - rewrite Len. apply Z.le_refl.
      - right;exact Apart. }
    rewrite (Old _ StartBound) in Start. rewrite (Old _ SizeBound) in Size.
    exact (Before f i o n (conj Less (conj Start Size))).
Qed.
End Provenance.
End AguaLPendingSliceRows.
Print Assumptions AguaLPendingSliceRows.standard AguaLPendingSliceRows.transfer
  AguaLPendingSliceRows.append.
