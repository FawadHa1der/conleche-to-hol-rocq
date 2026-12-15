(** Relate the source declarations after prelude insertion and hoisting
    to the live declaration rows at the end of preparation. Row evidence
    is for a real index, never the out-of-range default. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax Frontend SourcePreludeParse SourcePreparation
  SourceHoistIndex SourceHoistDecodedIndex X64Words AguaLFrontUtf8Declarations
  AguaLFrontFullDeclarationRow AguaLFrontFullDeclarationArena.
Import ListNotations X64Words SourceHoistDecodedIndex AguaLFrontUtf8Declarations
  AguaLFrontFullDeclarationRow AguaLFrontFullDeclarationArena.
Unset Implicit Arguments.
Module AguaLPreparedSourceRows.
Local Opaque SourcePreludeParse.state SourcePreparation.prepare.

Definition preparedDecls user :=
  SourcePreparation.prepare SourcePreludeParse.declarations (st_decls user).

Definition Row levels m raw i d :=
  exists original, nth_error raw i = Some original /\
    decodeDeclaration original = Some d /\
    FullDeclarationRow levels m (W (Z.of_nat i)) original.

Lemma decoded_at raw rich :
  Related raw rich ->
  forall i d, nth_error rich i = Some d <->
    exists original, nth_error raw i = Some original /\
      decodeDeclaration original = Some d.
Proof.
  unfold Related. intro Decode. induction Decode as [|x y xs ys Head Tail IH]; intros i d.
  - split.
    + destruct i; discriminate.
    + intros [original [Read _]]. destruct i; discriminate.
  - destruct i as [|i].
    + split.
      * intro Read. injection Read as Eq. subst d. exists x. exact (conj eq_refl Head).
      * intros [original [Read Same]]. injection Read as Eq. subst original.
        rewrite Head in Same. exact Same.
    + exact (IH i d).
Qed.

Lemma decoded_row levels m raw rich :
  Related raw rich -> FullDeclarationArena levels m raw ->
  forall i d, nth_error rich i = Some d <-> Row levels m raw i d.
Proof.
  intros Decode [_ Rows] i d. rewrite (decoded_at _ _ Decode). split.
  - intros [original [Read Same]]. exists original.
    exact (conj Read (conj Same (Rows i original Read))).
  - intros [original [Read [Same _]]]. exists original. exact (conj Read Same).
Qed.

Definition SourceRows user levels m raw :=
  let rich := preparedDecls user in
  U (fullDeclarationCount m) = Z.of_nat (List.length rich) /\
  (forall i d, nth_error rich i = Some d <-> Row levels m raw i d) /\
  (forall d, In d (st_decls user) -> exists i, Row levels m raw i d) /\
  SourceHoistIndex.build rich = SourceHoistIndex.build raw /\
  (forall i k j, In j (SourceHoistIndex.edges rich i k) <->
    In j (SourceHoistIndex.edges raw i k)).

Theorem source_rows user levels m raw :
  Related raw (preparedDecls user) ->
  FullDeclarationArena levels m raw ->
  SourceRows user levels m raw.
Proof.
  intros Decode Arena.
  pose proof (decoded_row _ _ _ _ Decode Arena) as Rows.
  split.
  - exact (eq_trans (proj1 Arena) (f_equal Z.of_nat (@Forall2_length _ _ _ _ _ Decode))).
  - split; [exact Rows|]. split.
    + intros d Member.
      destruct (@In_nth_error _ _ _ (SourcePreparation.keeps SourcePreludeParse.declarations
        (st_decls user) d Member)) as [i At].
      exists i. exact (proj1 (Rows i d) At).
    + split.
      * exact (SourceHoistDecodedIndex.build _ _ Decode).
      * exact (SourceHoistDecodedIndex.edges _ _ Decode).
Qed.

End AguaLPreparedSourceRows.
Print Assumptions AguaLPreparedSourceRows.decoded_row.
Print Assumptions AguaLPreparedSourceRows.source_rows.
