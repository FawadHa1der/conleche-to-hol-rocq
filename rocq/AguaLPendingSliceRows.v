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
  { destruct Tier as [Zero|One];subst u;destruct f,g;try discriminate;
      destruct Different as [Bad|Bad];first [discriminate Bad | exfalso;apply Bad;reflexivity]. }
  unfold field,readWord in Start,Size.
  rewrite append_array_frame in Start,Size by
    (first [exact D | destruct f,g;discriminate]).
  exact (conj Start Size).
Qed.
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
  assert (Upper : U i <= U (count (layout f) m (W 0))).
  { unfold count at 1 in Live.
    rewrite (append_control (layout f) m (W 0) vs j (count (layout f) m (W 0)) hash
      (add (countAddress (layout f)) (W 0)) (constructor_schema_wf (family f)) eq_refl),
      X64Words.eqb_refl in Live.
    cbn [andb] in Live.
    destruct (bound (add (countAddress (layout f)) (W 0)) (words m (tier0 1))) eqn:Bound;
      try rewrite Bound in Live.
    - rewrite add_unsigned in Live. change (U (W 1)) with 1 in Live.
      rewrite Z.mod_small in Live by
        (pose proof (U_range (count (layout f) m (W 0))); unfold wordModulus;lia).
      lia.
    - change (U i < U (count (layout f) m (W 0))) in Live. lia. }
  assert (StartBound : U (startCol f) < U (recordWidth (layout f))) by (destruct f;reflexivity).
  assert (SizeBound : U (sizeCol f) < U (recordWidth (layout f))) by (destruct f;reflexivity).
  destruct (Z.eq_dec (U i) (U (count (layout f) m (W 0)))) as [Same|Other].
  - apply U_injective in Same. subst i.
    rewrite (append_complete_field (layout f) m (W 0) vs j hash _ (constructor_schema_wf (family f)) Room
      StartBound Len) in Start.
    rewrite (append_complete_field (layout f) m (W 0) vs j hash _ (constructor_schema_wf (family f)) Room
      SizeBound Len) in Size.
    rewrite <- Start, <- Size. exact (Fresh eq_refl).
  - assert (Old : forall col, U col < U (recordWidth (layout f)) ->
        field (layout f) (appendRecord (layout f) m (W 0) vs j (count (layout f) m (W 0)) hash)
          (W 0) i col = field (layout f) m (W 0) i col).
    { intros col Small. apply append_field_old.
      - exact (constructor_schema_wf (family f)).
      - reflexivity.
      - reflexivity.
      - lia.
      - lia.
      - exact Small.
      - lia.
      - right;congruence. }
    rewrite (Old _ StartBound) in Start. rewrite (Old _ SizeBound) in Size.
    apply Before. split; [lia|exact (conj Start Size)].
Qed.
End Provenance.
End AguaLPendingSliceRows.
Print Assumptions AguaLPendingSliceRows.standard AguaLPendingSliceRows.transfer
  AguaLPendingSliceRows.append.
