(** Multiple recursors for a single indexed family. The projection
    reads the submitted signatures and closed computations independently
    of admission. The executable generates only one recursor. *)
From Stdlib Require Import List Bool Arith Lia.
From LeanPort Require Import Syntax Universes SemanticModel DeclarativeTyping PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import LimitDecl LimitGate LimitProject MultiDecl JoinLevel MultiExample.
From Joint Require DualPrefix LimitTelescope LimitDependent.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

(** Encode each well-scoped motive in the single shared parameter. *)
Fixpoint encode v :=
  match v with
  | VLZero => LZero
  | VLSucc x => LSucc (encode x)
  | VLMax x y => LMax (encode x) (encode y)
  | VLIMax x y => LIMax (encode x) (encode y)
  | VLParam _ => u
  end.
Definition proposal (r:entry) :=
  let d := recAt [alpha] (encode (snd r)) in
  Build_declaration (fst r) (decl_params d) (decl_type d)
    (decl_value d) (decl_kind_of d) (decl_hints d).

Lemma roundtrip v : vlevel_wf 1 v ->
  vlevel_of_level [alpha] (encode v) = Some v.
Proof.
  induction v; cbn [encode vlevel_of_level vlevel_wf]; intro h.
  - reflexivity.
  - now rewrite (IHv h).
  - now rewrite (IHv1 (proj1 h)), (IHv2 (proj2 h)).
  - now rewrite (IHv1 (proj1 h)), (IHv2 (proj2 h)).
  - assert (n = 0) by lia. subst. reflexivity.
Qed.

Lemma same_level v : level_eqb v v = true.
Proof.
  induction v; cbn; try reflexivity; try assumption; try apply name_eqb_refl;
    now rewrite IHv1, IHv2.
Qed.

(** The recursor name comes from the declaration. Unlike the executable
    generator, this adapter permits more than one name per owner. *)
Definition read_rec b c d L' R' f :=
  match LimitGate.signature f, decl_kind_of f with
  | Some F', DRecursor (Build_recursor_data [owner] 0 1 1 2 [x;y] false false) =>
    if name_eqb owner (decl_name b) && Nat.eqb (vcv_uvars F') 1 &&
       aligned b c d f x y then
      match LimitProject.equation (decl_params f) L' F' x,
            LimitProject.equation (decl_params f) R' F' y with
      | Some p, Some q => Some (F',[p;q])
      | _, _ => None
      end
    else None
  | _, _ => None
  end.

Fixpoint gather b c d L' R' fs :=
  match fs with
  | [] => Some ([],[])
  | f::rest =>
    match read_rec b c d L' R' f, gather b c d L' R' rest with
    | Some (sig,eqs), Some (sigs,more) => Some (sig::sigs,eqs ++ more)
    | _, _ => None
    end
  end.

Definition project b c d fs :=
  match LimitGate.signature b, LimitGate.signature c, LimitGate.signature d with
  | Some B', Some L', Some R' =>
    if Nat.eqb (vcv_uvars B') 1 && Nat.eqb (vcv_uvars L') 1 &&
       Nat.eqb (vcv_uvars R') 1 then
      match gather b c d L' R' fs with
      | Some (sigs,eqs) => Some (Build_VInductDecl (vcv_uvars B') 0
          [Build_VInductiveType B' [L';R']] sigs eqs)
      | None => None
      end
    else None
  | _, _, _ => None
  end.

Lemma read_one r : vlevel_wf 1 (snd r) ->
  read_rec indB ctorL ctorR lVal rVal (proposal r) =
    Some (MultiDecl.signature r, equations r).
Proof.
  destruct r as [n v]. cbn [snd]. intro h.
  unfold read_rec, LimitGate.signature, LimitProject.equation.
  cbn [proposal decl_type decl_name decl_params decl_kind_of recAt recursor fst snd
    LimitGate.recTy LimitGate.branch LimitGate.motive over_index rule_rhs CallReader.read].
  rewrite (roundtrip h).
  cbn.
  rewrite (same_level (encode v)). reflexivity.
Qed.

Lemma read_list rs : Forall (vlevel_wf 1) (levels rs) ->
  gather indB ctorL ctorR lVal rVal (map proposal rs) =
  Some (map MultiDecl.signature rs, flat_map equations rs).
Proof.
  induction rs as [|r rs ih]; [reflexivity|].
  cbn [levels map gather flat_map]. intro ws. inversion ws; subst.
  now rewrite (read_one (r:=r) (Forall_inv ws)), (ih (Forall_inv_tail ws)).
Qed.

Theorem projected rs : valid rs ->
  project indB ctorL ctorR (map proposal rs) = Some (MultiDecl.block rs).
Proof.
  intros [_ wf]. destruct project_signatures as [b [l r]].
  unfold project. rewrite b, l, r, (read_list wf). reflexivity.
Qed.

Lemma unique_names ns : NoDup ns -> names_unique ns = true.
Proof.
  induction 1 as [|n ns absent nd ih]; [reflexivity|].
  cbn [names_unique]. rewrite ih, andb_true_r. apply negb_true_iff.
  destruct (name_mem n ns) eqn:q; [apply name_mem_spec in q; contradiction|reflexivity].
Qed.

(** Distinct names suffice to clear preparation. The failure comes
    after derivation when verifying the submitted list. *)
Theorem prepared rs : valid rs ->
  prepare_inductive [] [indB] [ctorL;ctorR] (map proposal rs) =
    Accept ([alpha],0,[specB]).
Proof.
  intros [nd _].
  unfold prepare_inductive.
  cbn [indB decl_kind_of ind_names decl_name ctorL ctorR LimitGate.ctor app map].
  rewrite map_map.
  change (map (fun x => decl_name (proposal x)) rs) with (map (@fst name VLevel) rs).
  rewrite (unique_names nd).
  assert (empty : forall ns, forallb (fun n =>
    match find_decl n [] with None => true | _ => false end) ns = true)
    by (intro ns; apply forallb_forall; intros; reflexivity).
  rewrite empty.
  cbn [forallb decl_kind_of ind_is_unsafe ctor_is_unsafe].
  match goal with
    |- context[forallb ?f (map proposal rs)] => assert (same : forallb f (map proposal rs) = true)
      by (apply forallb_forall; intros d m; apply in_map_iff in m as [x [<- _]]; reflexivity)
  end.
  now rewrite same.
Qed.

Theorem no_pair n prior d e rest ds :
  admit_inductive n prior [indB] [ctorL;ctorR] (d::e::rest) <> Accept ds.
Proof.
  intro h. destruct (DualPrefix.one_recursor h) as [f [bad _]]. discriminate.
Qed.

Lemma verify_pair r s rest :
  verify_members (proposal r :: proposal s :: rest) [small] = Reject MalformedDeclaration.
Proof.
  cbn [verify_members find_decl]. destruct (name_eqb _ _) eqn:q; [|reflexivity].
  apply name_eqb_eq in q. rewrite q.
  change (Syntax.bind (verify_rec_metadata (proposal r) small)
    (fun _ => (Reject MalformedDeclaration : result unit)) = Reject MalformedDeclaration).
  unfold verify_rec_metadata. cbn [proposal recAt recursor small decl_params decl_kind_of].
  rewrite q, name_eqb_refl. unfold require.
  destruct (expr_eqb _ _), (recursor_data_eqb _ _ _ _); reflexivity.
Qed.

Theorem rejected_list n rs : valid rs -> 2 <= length rs ->
  attempt n (map proposal rs) = failure n.
Proof.
  intros ok two. unfold attempt, admit_inductive. rewrite (prepared ok).
  change (Syntax.bind (build n) (fun out =>
      Syntax.bind (verify_members ([indB] ++ [ctorL;ctorR] ++ map proposal rs) out)
        (fun _ => Accept (out ++ []))) = failure n).
  rewrite generated. unfold failure. destruct (2 <=? n); [|reflexivity].
  destruct rs as [|r [|s rest]]; [inversion two|cbn in two;lia|].
  change (Syntax.bind (verify_members (proposal r::proposal s::map proposal rest) [small])
    (fun _ => Accept (LimitGate.block ++ [])) = Reject MalformedDeclaration).
  now rewrite verify_pair.
Qed.

Definition matches rs :=
  match rs with
  | [(n,VLZero)] => name_eqb n nameF
  | _ => false
  end.

Lemma verify_single r :
  verify_members [proposal r] [small] =
  if matches [r] then Accept tt else Reject MalformedDeclaration.
Proof.
  destruct r as [n v]. cbn [verify_members find_decl proposal decl_name matches fst].
  destruct (name_eqb n (decl_name small)) eqn:q.
  - apply name_eqb_eq in q. subst n. destruct v; reflexivity.
  - change (name_eqb n nameF = false) in q.
    destruct v; try reflexivity. now rewrite q.
Qed.

(** Complete verdict on the encoded class. In particular the level
    expression must literally be zero. Equal evaluations do not suffice. *)
Theorem verdict n rs : valid rs ->
  attempt n (map proposal rs) =
  if 2 <=? n then
    if matches rs then Accept LimitGate.block else Reject MalformedDeclaration
  else Decline OutOfFuel.
Proof.
  intro ok. destruct rs as [|r [|s rest]].
  - destruct n as [|[|n]]; reflexivity.
  - unfold attempt, admit_inductive. rewrite (prepared ok).
    change (Syntax.bind (build n) (fun out =>
      Syntax.bind (verify_members [indB;ctorL;ctorR;proposal r] out)
        (fun _ => Accept (out ++ []))) =
      if 2 <=? n then
        if matches [r] then Accept LimitGate.block else Reject MalformedDeclaration
      else Decline OutOfFuel).
    rewrite generated. destruct (2 <=? n); [|reflexivity].
    change (Syntax.bind (verify_members [proposal r] [small])
      (fun _ => Accept LimitGate.block) =
      if matches [r] then Accept LimitGate.block else Reject MalformedDeclaration).
    rewrite verify_single. destruct (matches [r]); reflexivity.
  - rewrite (rejected_list n ok ltac:(cbn;lia)). destruct r as [x []]; reflexivity.
Qed.

Theorem admitted_iff prior n rs ds : valid rs ->
  (admit_inductive n prior [indB] [ctorL;ctorR] (map proposal rs) = Accept ds <->
   DualPrefix.fresh_names prior /\ 2 <= n /\ rs = [(nameF,VLZero)] /\
   ds = LimitGate.block ++ prior).
Proof.
  intro ok. rewrite DualPrefix.transport.
  change (admit_inductive n [] [indB] [ctorL;ctorR] (map proposal rs))
    with (attempt n (map proposal rs)).
  rewrite (verdict n ok), <- Nat.leb_le.
  split.
  - intros [fresh [h out]]. destruct (2 <=? n); [|discriminate].
    split; [exact fresh|]. split; [reflexivity|]. split; [|exact out].
    destruct rs as [|[x v] [|r rest]]; [discriminate| |destruct v;discriminate].
    destruct v; try discriminate.
    unfold matches in h. destruct (name_eqb x nameF) eqn:nm; [|discriminate].
    apply name_eqb_eq in nm. now subst x.
  - intros [fresh [fuel [-> out]]]. rewrite fuel. exact (conj fresh (conj eq_refl out)).
Qed.

(** The two concrete proposals have distinct recursor names. Their
    metadata match their own signatures and rules, preparation succeeds,
    and the declarative reader recovers all four equations in order. *)
Definition boundary rs :=
  project indB ctorL ctorR (map proposal rs) = Some (MultiDecl.block rs) /\
  map decl_name (map proposal rs) = [nameF;nameG] /\
  Forall (fun d => decl_params d = [alpha] /\ verify_rec_metadata d d = Accept tt)
    (map proposal rs) /\
  prepare_inductive [] [indB] [ctorL;ctorR] (map proposal rs) = Accept ([alpha],0,[specB]) /\
  (forall n, attempt n (map proposal rs) = failure n) /\
  VEnvDeclsWF [VDInduct (MultiDecl.block rs)] (world rs).

Theorem examples : boundary both /\ boundary capped.
Proof.
  destruct cases as [_ [_ [_ [b c]]]].
  split.
  - split; [exact (projected b)|]. split; [reflexivity|].
    split; [repeat constructor|]. split; [exact (prepared b)|].
    split; [intro n; exact (rejected_list n b (le_n 2))|exact (trace b)].
  - split; [exact (projected c)|]. split; [reflexivity|].
    split; [repeat constructor|]. split; [exact (prepared c)|].
    split; [intro n; exact (rejected_list n c (le_n 2))|exact (trace c)].
Qed.

(** The arity mismatch is sufficient for rejection, but is not
    necessary. Keep only the second level and give it the canonical
    recursor name. Both levels still fail metadata comparison. *)
Theorem isolated n :
  attempt n [proposal starter] = failure n /\
  attempt n [proposal (nameF,delayed)] = failure n /\
  attempt n [proposal (nameF,floor4)] = failure n.
Proof. destruct n as [|[|n]]; repeat split; reflexivity. Qed.

Definition zero_alias := VLIMax (VLSucc a) VLZero.
Theorem controls n :
  vlevel_equiv zero_alias VLZero /\
  attempt n [proposal (nameF,zero_alias)] = failure n /\
  attempt n [small;proposal booster] = failure n /\
  attempt n [small;small] = Reject DuplicateDeclaration /\
  project indB ctorR ctorL (map proposal both) = None.
Proof.
  split; [intro; reflexivity|].
  destruct n as [|[|n]]; repeat split; reflexivity.
Qed.

(** A proposition-valued motive can preserve all injectivity fields
    and still fail the operational signature check. *)
Theorem conservative_rejection v : vlevel_wf 1 v -> vlevel_equiv v VLZero ->
  v <> VLZero ->
  project indB ctorL ctorR [proposal (nameF,v)] = Some (MultiDecl.block [(nameF,v)]) /\
  VEnvDeclsWF [VDInduct (MultiDecl.block [(nameF,v)])] (world [(nameF,v)]) /\
  DefEqInjectivity (world [(nameF,v)]) /\
  (forall n, attempt n [proposal (nameF,v)] = failure n).
Proof.
  intros w z diff.
  assert (ok : valid [(nameF,v)]).
  { split; [exact (proj1 (proj1 cases))|constructor; [exact w|constructor]]. }
  split; [exact (projected ok)|]. split; [exact (trace ok)|].
  split; [exact (LimitDependent.prop_safe w z)|].
  intro n. change (attempt n (map proposal [(nameF,v)]) = failure n).
  rewrite (verdict n ok). destruct v; [contradiction|..]; reflexivity.
Qed.

Theorem rejected_alias : DefEqInjectivity (world [(nameF,zero_alias)]) /\
  (forall n, attempt n [proposal (nameF,zero_alias)] = failure n).
Proof.
  exact (proj2 (proj2 (@conservative_rejection zero_alias (conj (le_n 1) I)
    (fun _ => eq_refl) ltac:(discriminate)))).
Qed.

Print Assumptions conservative_rejection.
Print Assumptions rejected_alias.
Print Assumptions roundtrip.
Print Assumptions same_level.
Print Assumptions read_one.
Print Assumptions read_list.
Print Assumptions projected.
Print Assumptions unique_names.
Print Assumptions prepared.
Print Assumptions no_pair.
Print Assumptions verify_pair.
Print Assumptions rejected_list.
Print Assumptions verify_single.
Print Assumptions verdict.
Print Assumptions admitted_iff.
Print Assumptions examples.
Print Assumptions isolated.
Print Assumptions controls.
