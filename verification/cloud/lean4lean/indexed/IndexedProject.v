(** A projector for the one-index, one-field blocks. Preserve the original
    constant names and read the executable types and rule RHS. The checks
    below align the telescopes. Admission is a separate hypothesis. *)
From Stdlib Require Import List Bool Arith.
From LeanPort Require Import Syntax SemanticModel TypingLemmas EnvDeclTheory Inductive.
From Joint Require Import Singleton IndexedDecl.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint read (ps : list name) (k : nat) (e : expr) : option VExpr :=
  let binary op a b depth :=
    match read ps k a, read ps depth b with
    | Some x, Some y => Some (op x y)
    | _, _ => None
    end in
  match e with
  | EBVar i => if i <? k then Some (VBVar i) else None
  | ESort u => option_map VSort (vlevel_of_level ps u)
  | EConst n [] => Some (VConst n [])
  | EApp a b => binary VApp a b k
  | ELam _ _ a b => binary VLam a b (S k)
  | EPi _ _ a b => binary VForallE a b (S k)
  | _ => None
  end.

Lemma read_scoped ps e k t :
  read ps k e = Some t -> vclosedN k t /\ vlevelWF (length ps) t.
Proof.
  revert k t. induction e; intros k t h; cbn [read] in h; try discriminate.
  { destruct (n <? k) eqn:ok; [|discriminate]. injection h as <-.
    split; [now apply Nat.ltb_lt|exact I]. }
  { destruct (vlevel_of_level ps l) as [v|] eqn:ok; [|discriminate].
    injection h as <-. split; [exact I|exact (@vlevel_of_level_wf ps l v ok)]. }
  { destruct l; [|discriminate]. injection h as <-. split; constructor. }
  all: destruct (read ps k e1) as [x|] eqn:a; [|discriminate];
    match type of h with context [read _ ?d ?e] =>
      destruct (read ps d e) as [y|] eqn:step; [|discriminate] end;
    injection h as <-; destruct (IHe1 _ _ a), (IHe2 _ _ step);
    cbn [vclosedN vlevelWF]; tauto.
Qed.

Definition signature d :=
  option_map (fun ty => Build_VConstVal
    (Build_VConstant (length (decl_params d)) ty) (decl_name d))
    (read (decl_params d) 0 (decl_type d)).

(** Check that both index and major domains agree, that the minor
    returns the motive at the constructor's actual index and major,
    and that the rule uses the same binder annotations. *)
Definition aligned b c f rhs :=
  match decl_type b, decl_type c, decl_type f, rhs with
  | EPi _ _ d (ESort _), EPi _ _ a (EApp head i),
    EPi _ _ (EPi _ _ d' (EPi _ _ t (ESort _)) as m)
      (EPi _ _ (EPi _ _ a' r as h) (EPi _ _ d'' (EPi _ _ t' v))),
    ELam _ _ m' (ELam _ _ h' (ELam _ _ a'' _)) =>
      let x := EBVar 0 in
      let major := EApp (EConst (decl_name c) []) x in
      expr_eqb head (EConst (decl_name b) []) &&
      expr_eqb d d' && expr_eqb d d'' &&
      expr_eqb t (EApp head x) && expr_eqb t t' &&
      expr_eqb v (EApp (EApp (EBVar 3) (EBVar 1)) x) &&
      expr_eqb a a' && expr_eqb r (EApp (EApp (EBVar 1) i) major) &&
      expr_eqb m m' && expr_eqb h h' && expr_eqb a a''
  | _, _, _, _ => false
  end.

(** In the recursor codomain, insert the field underneath index and
    major. Instantiate those two binders in that order. The index i is
    read under the constructor's field, with any redex still present. *)
Definition equation (c f : VConstVal) rhs :=
  match vcv_type c, vcv_type f with
  | VForallE a (VApp _ i),
    VForallE m (VForallE h (VForallE _ (VForallE _ cod))) =>
      let u := vcv_uvars f in
      let rec := VConst (vcv_name f) (vlevel_params u) in
      let major := VApp (VConst (vcv_name c) []) (VBVar 0) in
      let lhs := VApp (VApp (VApp (VApp rec (VBVar 2)) (VBVar 1)) i) major in
      let ty := vinst0 (vinst (vliftN 1 2 cod) i 1) major in
      Some (Build_VDefEq u (VLam m (VLam h (VLam a lhs))) rhs
        (VForallE m (VForallE h (VForallE a ty))))
  | _, _ => None
  end.

(** The signature reader and metadata checks also serve HiddenProject.
    The two adapters differ in the index count, telescope alignment and
    the way the index arguments of the equation are supplied. *)
Definition project_block
    (check : declaration -> declaration -> declaration -> expr -> bool)
    (iota : VConstVal -> VConstVal -> VExpr -> option VDefEq) b c f rhs :=
  if check b c f rhs then
    match signature b, signature c, signature f, read (decl_params f) 0 rhs with
    | Some b', Some c', Some f', Some body =>
      option_map (fun df => Build_VInductDecl 0 0
        [Build_VInductiveType b' [c']] [f'] [df]) (iota c' f' body)
    | _, _, _, _ => None
    end
  else None.

Definition project_with count check iota (env : environment) :=
  match env with
  | [f;c;b] =>
    match decl_params b, decl_params c, decl_kind_of b, decl_kind_of c, decl_kind_of f with
    | [], [], DInductive (Build_inductive_data 0 ix [n] [k] 0 false false false),
      DConstructor (Build_constructor_data p 0 0 1 false),
      DRecursor (Build_recursor_data [q] 0 ri 1 1 [Build_recursor_rule j 1 rhs] false false) =>
        if Nat.eqb ix count && Nat.eqb ri count &&
           name_eqb (decl_name b) n && name_eqb n p && name_eqb n q &&
           name_eqb (decl_name c) k && name_eqb k j &&
           name_eqb (decl_name f) (rec_name n)
        then project_block check iota b c f rhs else None
    | _, _, _, _, _ => None
    end
  | _ => None
  end.

Definition project := project_with 1 aligned equation.
Definition source (w : bool) := if w then Wrapped else Direct.
Definition arity (w : bool) := if w then 0 else 1.
Definition target_level (w : bool) := if w then VLZero else VLParam 0.

(** Both sizes can be read for each shape. Only the generator and the
    admission check determine which pairings can actually be returned. *)
Lemma project_proposal w large :
  project [recAt (source w) large; constructor_at (source w); family (source w)] =
  Some (decl w (if large then 1 else 0) (if large then VLParam 0 else VLZero)).
Proof. destruct w, large; reflexivity. Qed.

Lemma project_singleton w :
  project (block (source w)) = Some (decl w (arity w) (target_level w)).
Proof. unfold block. rewrite project_proposal. destruct w; reflexivity. Qed.

Theorem project_generated n w env :
  build n (source w) = Accept env ->
  project env = Some (decl w (arity w) (target_level w)).
Proof.
  rewrite generated. destruct (2 <=? n); [|discriminate].
  injection 1 as <-. apply project_singleton.
Qed.

Theorem project_admitted n w recs env :
  admit_inductive n [] [family (source w)] [constructor_at (source w)] recs = Accept env ->
  project env = Some (decl w (arity w) (target_level w)).
Proof.
  intro h. destruct (recursors_forced h) as [_ ->]. apply project_singleton.
Qed.

(** Negative controls. Change only the major's index from #0 to #1,
    only the field's universe, or only the constructor's result index.
    The first two mutations retain the original binder counts. *)
Local Definition retype d ty := Build_declaration (decl_name d) (decl_params d)
  ty (decl_value d) (decl_kind_of d) (decl_hints d).

Local Definition bad_major :=
  retype (recAt Direct true)
    (EPi motiveName BDefault (Singleton.motive Direct true)
      (EPi maker BDefault (Singleton.minor Direct)
        (with_index Direct (EPi major BDefault (EApp Singleton.B (EBVar 1))
          (EApp (EApp (EBVar 3) (EBVar 1)) (EBVar 0)))))).

Local Definition bad_field :=
  retype (constructor_at Direct)
    (EPi field BDefault (ESort (LSucc LZero)) (target Direct (EBVar 0))).

Theorem reject_misaligned :
  project [bad_major; constructor_at Direct; family Direct] = None /\
  project [recAt Direct true; bad_field; family Direct] = None /\
  project [recAt Direct true; constructor_at Wrapped; family Direct] = None.
Proof. repeat split; reflexivity. Qed.

Print Assumptions read_scoped.
Print Assumptions project_proposal.
Print Assumptions project_singleton.
Print Assumptions project_generated.
Print Assumptions project_admitted.
Print Assumptions reject_misaligned.
