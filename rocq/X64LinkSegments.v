(** Small, composable summaries of checked chunks. Compute each local
    label list and span once. The global VM check only sees definitions
    and references. It never evaluates the concatenated parser or byte
    image and never has to reify a successful trie in the proof term. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64SizedHost X64ImageBlock
  X64LinkedBlocks X64LabelIndex X64IndexedSymbols X64IndexedBlocks X64TargetRefs.
Import ListNotations X64Words X64 X64Parse X64SizedHost X64ImageBlock
  X64LinkedBlocks X64LabelIndex X64IndexedSymbols X64IndexedBlocks X64TargetRefs.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64LinkSegments.

Definition offsets := list (string * Z).
Record Segment (start lo hi : Z) (bs : list block) (ds : offsets) (rs : list offsets)
    : Prop := {
  segment_entries : entries (lo - start) (sizedProgram bs) = ds;
  segment_extent : lo + Z.of_nat (List.length (imageBytes bs)) = hi;
  segment_size : lo + totalBytes (sizedProgram bs) = hi;
  segment_valid : forall t, forallb (refsOK t) rs = true -> VerifiedBlocks start t lo bs
}.

Lemma segment_one start lo hi b ds rs :
  validBlock (localTargets b) lo (sourceBlock b) (encodings b) = true ->
  entries (lo - start) (sizes b) = ds ->
  lo + Z.of_nat (List.length (blockBytes b)) = hi ->
  covered start b rs = true ->
  Segment start lo hi [b] ds [rs].
Proof.
  intros Valid Labels Span Cover.
  constructor.
  - cbn [sizedProgram]. now rewrite app_nil_r.
  - cbn [imageBytes]. now rewrite app_nil_r.
  - cbn [sizedProgram]. rewrite app_nil_r.
    unfold sizes. rewrite (layout_size _ _ _ _ Valid). exact Span.
  - intros t Check. cbn [forallb] in Check. rewrite andb_true_r in Check.
    constructor; [exact Valid|exact (covered_targets _ _ _ _ Cover Check)|constructor].
Qed.

(** Preserve the syntactic head of the computed theorem. Comparing
    two convertible applications of validBlock directly may re-evaluate
    an entire chunk. Compare its four arguments separately instead. *)
Definition directive_eq_dec : forall x y : directive, {x = y} + {x <> y}.
Proof. decide equality; [apply String.string_dec|apply instruction_dec]. Defined.
Definition same_directives (xs ys : list directive) : bool :=
  if list_eq_dec directive_eq_dec xs ys then true else false.
Lemma same_directives_eq xs ys : same_directives xs ys = true -> xs = ys.
Proof. unfold same_directives. destruct (list_eq_dec _ xs ys); [trivial|discriminate]. Qed.

Lemma segment_literal start lo hi b ds rs symbols pos parsed rows :
  validBlock symbols pos parsed rows = true ->
  symbols = localTargets b -> pos = lo ->
  same_directives parsed (sourceBlock b) = true -> rows = encodings b ->
  entries (lo - start) (sizes b) = ds ->
  lo + Z.of_nat (List.length (blockBytes b)) = hi ->
  covered start b rs = true ->
  Segment start lo hi [b] ds [rs].
Proof.
  intros Valid Symbols Position Parsed Rows.
  apply same_directives_eq in Parsed.
  rewrite Symbols, Position, Parsed, Rows in Valid.
  exact (segment_one start lo hi b ds rs Valid).
Qed.

Lemma sized_app xs ys :
  sizedProgram (xs ++ ys) = sizedProgram xs ++ sizedProgram ys.
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  cbn [app sizedProgram]. now rewrite IH, app_assoc.
Qed.

Lemma image_app xs ys :
  imageBytes (xs ++ ys) = imageBytes xs ++ imageBytes ys.
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  cbn [app imageBytes]. now rewrite IH, app_assoc.
Qed.

Lemma verified_app start t lo xs ys :
  VerifiedBlocks start t lo xs ->
  VerifiedBlocks start t (lo + Z.of_nat (List.length (imageBytes xs))) ys ->
  VerifiedBlocks start t lo (xs ++ ys).
Proof.
  intro Left. induction Left as [lo|lo b rest Valid Targets Tail IH]; intro Right.
  - cbn [imageBytes List.length] in Right. now rewrite Z.add_0_r in Right.
  - cbn [app]. constructor; [exact Valid|exact Targets|].
    apply IH. cbn [imageBytes] in Right.
    now rewrite app_length, Nat2Z.inj_add, Z.add_assoc in Right.
Qed.

Lemma segment_app {start lo mid hi xs ys ds es rs ss} :
  Segment start lo mid xs ds rs ->
  Segment start mid hi ys es ss ->
  Segment start lo hi (xs ++ ys) (ds ++ es) (rs ++ ss).
Proof.
  intros [Xlabels Xspan Xsize Xcheck] [Ylabels Yspan Ysize Ycheck].
  constructor.
  - rewrite sized_app, entries_app, Xlabels.
    replace (lo - start + totalBytes (sizedProgram xs)) with (mid - start) by lia.
    now rewrite Ylabels.
  - rewrite image_app, app_length, Nat2Z.inj_add. lia.
  - rewrite sized_app, total_bytes_app. lia.
  - intros t Check. rewrite forallb_app, andb_true_iff in Check.
    apply verified_app; [exact (Xcheck t (proj1 Check))|].
    rewrite Xspan. exact (Ycheck t (proj2 Check)).
Qed.

Definition linked (ds : offsets) (rs : list offsets) : bool :=
  match build ds with
  | None => false
  | Some t => forallb (refsOK t) rs
  end.

Theorem segment_index start hi bs ds rs :
  Segment start start hi bs ds rs ->
  linked ds rs = true ->
  (exists t, build (entries 0 (sizedProgram bs)) = Some t /\
    VerifiedBlocks start t start bs) /\
  start + Z.of_nat (List.length (imageBytes bs)) = hi.
Proof.
  intros [Labels Span _ Check]. rewrite Z.sub_diag in Labels.
  unfold linked. destruct (build ds) as [t|] eqn:Built; [|discriminate].
  intro Targets. split; [|exact Span]. exists t. split.
  - now rewrite Labels.
  - exact (Check t Targets).
Qed.

Definition hasOffset (ds : offsets) (name : string) (off : Z) :=
  existsb (fun p => String.eqb (fst p) name && Z.eqb (snd p) off) ds.

Theorem segment_label start hi bs ds rs name off :
  Segment start start hi bs ds rs ->
  (exists t, build (entries 0 (sizedProgram bs)) = Some t /\
    VerifiedBlocks start t start bs) ->
  hasOffset ds name off = true ->
  sizedLabels start (sizedProgram bs) name = W (start + off).
Proof.
  intros [Labels _ _ _] [t [Built _]] Has.
  rewrite Z.sub_diag in Labels. unfold hasOffset in Has.
  apply existsb_exists in Has as [[key delta] [Here Same]].
  cbn [fst snd] in Same. apply andb_true_iff in Same as [Key Value].
  apply String.eqb_eq in Key. apply Z.eqb_eq in Value. subst key delta.
  rewrite <- Labels in Here.
  apply (proj2 (proj2 (build_ok _ _ Built) name off)) in Here.
  rewrite <- (proj2 (index_agrees _ _ Built) start name).
  unfold indexedLabels. now rewrite Here.
Qed.

End X64LinkSegments.
Print Assumptions X64LinkSegments.segment_label.
Print Assumptions X64LinkSegments.segment_one.
Print Assumptions X64LinkSegments.segment_app.
Print Assumptions X64LinkSegments.segment_index.
