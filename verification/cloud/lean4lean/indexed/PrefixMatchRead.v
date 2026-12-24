(** A reader for mixed concrete histories. The executable environment is
    newest first. An inductive record consumes its own constructors and
    family at the time the recursor is read. No input list of block
    boundaries or candidate motive levels is supplied by the caller. *)
From Stdlib Require Import List Sorting.Permutation.
From LeanPort Require Import Syntax SemanticModel EnvDeclTheory.
From Joint Require Import IndexedProject HiddenProject SingletonStep
  CallReader LimitGate LimitProject PrefixMatchReplay.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition signs ds tr :=
  Permutation (map LimitGate.signature ds) (map (@Some VConstVal) (flat_map constants tr)).

Lemma signature_ext d cv : IndexedProject.signature d = Some cv ->
  LimitGate.signature d = Some cv.
Proof.
  unfold IndexedProject.signature, LimitGate.signature.
  destruct (IndexedProject.read (decl_params d) 0 (decl_type d)) as [A|] eqn:h;
    [|discriminate]. rewrite (CallReader.extends h). auto.
Qed.

Lemma read_three check iota b c f rhs d :
  IndexedProject.project_block check iota b c f rhs = Some d ->
  signs [f;c;b] [VDInduct d].
Proof.
  unfold IndexedProject.project_block.
  destruct (check b c f rhs); [|discriminate].
  destruct (IndexedProject.signature b) as [B|] eqn:p; [|discriminate].
  destruct (IndexedProject.signature c) as [C|] eqn:q; [|discriminate].
  destruct (IndexedProject.signature f) as [F|] eqn:r; [|discriminate].
  destruct (IndexedProject.read (decl_params f) 0 rhs) as [t|]; [|discriminate].
  destruct (iota C F t); [|discriminate]. injection 1 as <-.
  unfold signs. cbn [map]. rewrite (signature_ext p),(signature_ext q),(signature_ext r).
  exact (Permutation_rev [Some F;Some C;Some B]).
Qed.

Lemma with_three count check iota b c f d :
  IndexedProject.project_with count check iota [f;c;b] = Some d ->
  signs [f;c;b] [VDInduct d].
Proof.
  unfold IndexedProject.project_with. intro h.
  repeat lazymatch type of h with
  | context [match ?x with _ => _ end] => destruct x; try discriminate
  end.
  exact (read_three h).
Qed.

Lemma singleton_signs f c b d :
  SingletonStep.project_block [f;c;b] = Some d ->
  signs [f;c;b] [VDInduct d].
Proof.
  unfold SingletonStep.project_block.
  destruct (IndexedProject.project [f;c;b]) eqn:found.
  - injection 1 as <-. exact (with_three found).
  - intro h. exact (with_three h).
Qed.

Lemma dual_signs f l r b d :
  LimitProject.project [f;l;r;b] = Some d ->
  signs [f;l;r;b] [VDInduct d].
Proof.
  unfold LimitProject.project.
  destruct (LimitGate.signature b) as [B|] eqn:i; [|discriminate].
  destruct (LimitGate.signature l) as [L|] eqn:j; [|discriminate].
  destruct (LimitGate.signature r) as [R|] eqn:k; [|discriminate].
  destruct (LimitGate.signature f) as [F|] eqn:m; [|discriminate].
  intro h. repeat lazymatch type of h with
  | context [match ?x with _ => _ end] => destruct x; try discriminate
  end.
  injection h as <-. unfold signs. cbn [map]. rewrite i,j,k,m.
  eapply Permutation_trans; [exact (Permutation_rev [Some F;Some L;Some R;Some B])|].
  apply perm_skip, perm_swap.
Qed.

(** Core unfolding uses DDefinition and DTheorem, not DOpaque.
    Do not silently forget unsupported entries (primitives, quotients,
    unsafe or partial declarations, or isolated constructors). *)
Definition read_plain d :=
  match LimitGate.signature d with
  | None => None
  | Some cv =>
    match decl_kind_of d, decl_value d with
    | DAssumption, None => Some (VDAxiom cv)
    | (DDefinition | DTheorem), Some body =>
        option_map (fun v => VDDef (Build_VDefVal cv v))
          (CallReader.read (decl_params d) 0 body)
    | DOpaque, Some body =>
        option_map (fun v => VDOpaque (Build_VDefVal cv v))
          (CallReader.read (decl_params d) 0 body)
    | _, _ => None
    end
  end.

Lemma plain_signs e d : read_plain e = Some d -> signs [e] [d].
Proof.
  unfold read_plain. destruct (LimitGate.signature e) eqn:s; [|discriminate].
  destruct (decl_kind_of e), (decl_value e); try discriminate;
    try (destruct (CallReader.read (decl_params e) 0 e0); [|discriminate]);
    injection 1 as <-; unfold signs; cbn [map]; rewrite s; apply Permutation_refl.
Qed.

Inductive span := plain | triple | quadruple.
Definition width d :=
  match decl_kind_of d with
  | DRecursor data => match rec_num_minors data with
                      | 1 => triple
                      | 2 => quadruple
                      | _ => plain
                      end
  | _ => plain
  end.

Definition join (d:option VDecl) (tr:option (list VDecl)) :=
  match d,tr with
  | Some head, Some tail => Some (head::tail)
  | _, _ => None
  end.

Fixpoint scan ds :=
  match ds with
  | [] => Some []
  | f::xs =>
    match width f with
    | plain => join (read_plain f) (scan xs)
    | triple =>
      match xs with
      | c::b::rest =>
        join (option_map VDInduct (SingletonStep.project_block [f;c;b])) (scan rest)
      | _ => None
      end
    | quadruple =>
      match xs with
      | l::r::b::rest =>
        join (option_map VDInduct (LimitProject.project [f;l;r;b])) (scan rest)
      | _ => None
      end
    end
  end.

Lemma append_signs chunk xs d tr :
  signs chunk [d] -> signs xs tr -> signs (chunk ++ xs) (d::tr).
Proof.
  unfold signs. cbn [flat_map]. rewrite app_nil_r, !map_app. apply Permutation_app.
Qed.

Theorem scan_signs : forall ds tr, scan ds = Some tr -> signs ds tr.
Proof.
  fix ih 1. intros [|f xs] tr h.
  - injection h as <-. constructor.
  - cbn [scan] in h. destruct (width f) in h.
    + destruct (read_plain f) as [d|] eqn:p; [|discriminate].
      destruct (scan xs) as [ts|] eqn:q; [|discriminate].
      injection h as <-. exact (append_signs (plain_signs p) (ih _ _ q)).
    + destruct xs as [|c [|b rest]]; try discriminate.
      destruct (SingletonStep.project_block [f;c;b]) as [d|] eqn:p; [|discriminate].
      destruct (scan rest) as [ts|] eqn:q; [|discriminate].
      injection h as <-. exact (append_signs (singleton_signs p) (ih _ _ q)).
    + destruct xs as [|l [|r [|b rest]]]; try discriminate.
      destruct (LimitProject.project [f;l;r;b]) as [d|] eqn:p; [|discriminate].
      destruct (scan rest) as [ts|] eqn:q; [|discriminate].
      injection h as <-. exact (append_signs (dual_signs p) (ih _ _ q)).
Qed.

Print Assumptions signature_ext.
Print Assumptions read_three.
Print Assumptions with_three.
Print Assumptions singleton_signs.
Print Assumptions dual_signs.
Print Assumptions plain_signs.
Print Assumptions append_signs.
Print Assumptions scan_signs.
