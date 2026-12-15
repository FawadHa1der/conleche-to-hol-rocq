(** Indexed value-group records from ConAgua/Arena/EnvRec.lean.
    EREC is an array of 64-bit words. Handle reads reject a nonzero
    upper half before constructing an arena index of the requested kind. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle.
Import ListNotations X64Words AguaLArenaHandle.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLEnvRec.

(** ConRon/Arena/Env.lean and ConRon/Arena/CheckerSplit.lean. *)
Inductive ValueKind := Defn | Thm | OpaqueValue.
Record IConstantVal := CV {
  cvName : handle NameKind;
  cvLevels : list (handle NameKind);
  cvType : handle ExprKind
}.
Record ValueGroup := VG {
  vgKind : ValueKind;
  cv : IConstantVal;
  jv : handle ExprKind
}.
Definition defaultVG := VG Defn (CV (H 0) [] (H 0)) (H 0).

Definition natAt (a : list word) (i : nat) : option nat :=
  option_map (fun w => Z.to_nat (U w)) (nth_error a i).

Definition handleAt (k : kind) (a : list word) i : option (handle k) :=
  match nth_error a i with
  | Some w => if (U w <? hmodulus)%Z then Some (decode w) else None
  | None => None
  end.

Fixpoint readHandles (k : kind) (a : list word) off (js : list nat) : option (list (handle k)) :=
  match js with
  | [] => Some []
  | j :: rest =>
    match handleAt k a (off + j), readHandles k a off rest with
    | Some h, Some hs => Some (h :: hs)
    | _, _ => None
    end
  end.

Definition hslice (k : kind) (a : list word) off cnt :=
  readHandles k a off (seq 0 cnt).
Definition hlist (k : kind) (a : list word) i :=
  match natAt a i, natAt a (i + 1) with
  | Some off, Some cnt => hslice k a off cnt
  | _, _ => None
  end.

Definition decCV (a : list word) q :=
  match handleAt NameKind a q, hlist NameKind a (q + 1), handleAt ExprKind a (q + 3) with
  | Some name, Some levels, Some ty => Some (CV name levels ty)
  | _, _, _ => None
  end.

Definition decVK (n : nat) : option ValueKind :=
  match n with 0 => Some Defn | 1 => Some Thm | 2 => Some OpaqueValue | _ => None end.

Definition decVG (a : list word) q :=
  match natAt a q with
  | Some code =>
    match decVK code, decCV a (q + 1), handleAt ExprKind a (q + 5) with
    | Some vk, Some header, Some val => Some (VG vk header val)
    | _, _, _ => None
    end
  | None => None
  end.

Definition ArrExt (a b : list word) : Prop :=
  forall i v, nth_error a i = Some v -> nth_error b i = Some v.

Local Opaque W U decode encode.
Lemma handleAt_spec k a i h :
  handleAt k a i = Some h <->
  exists w, nth_error a i = Some w /\ (U w < hmodulus)%Z /\ @decode k w = h.
Proof.
  unfold handleAt. split.
  - destruct (nth_error a i) as [w|]; [|discriminate].
    destruct (U w <? hmodulus)%Z eqn:Small; [|discriminate].
    intro Found. injection Found as Eq. exists w. split; [reflexivity|].
    split; [apply Z.ltb_lt; exact Small|exact Eq].
  - intros (w & Read & Small & Eq). rewrite Read, (proj2 (Z.ltb_lt _ _) Small), Eq. reflexivity.
Qed.

Lemma natAt_ext a b i n : ArrExt a b -> natAt a i = Some n -> natAt b i = Some n.
Proof.
  unfold natAt. intro Ext. destruct (nth_error a i) as [w|] eqn:Read; [|discriminate].
  rewrite (Ext _ _ Read). trivial.
Qed.

Lemma handleAt_ext k a b i x : ArrExt a b ->
  handleAt k a i = Some x -> handleAt k b i = Some x.
Proof.
  intro Ext. rewrite !handleAt_spec. intros (w & Read & Fit & Eq).
  exists w. exact (conj (Ext _ _ Read) (conj Fit Eq)).
Qed.

Theorem hslice_ext k a b off cnt xs : ArrExt a b ->
  hslice k a off cnt = Some xs -> hslice k b off cnt = Some xs.
Proof.
  intro Ext. unfold hslice. generalize (seq 0 cnt). intro js. revert xs.
  induction js as [|j rest IH]; intro xs; [trivial|].
  cbn [readHandles]. destruct (handleAt k a (off + j)) as [h|] eqn:Head; [|discriminate].
  destruct (readHandles k a off rest) as [hs|] eqn:Tail; [|discriminate].
  rewrite (handleAt_ext _ _ _ _ _ Ext Head).
  rewrite (IH hs ltac:(first [exact Tail | reflexivity])). trivial.
Qed.

Theorem hlist_ext k a b i xs : ArrExt a b ->
  hlist k a i = Some xs -> hlist k b i = Some xs.
Proof.
  intro Ext. unfold hlist.
  destruct (natAt a i) as [off|] eqn:Off; [|discriminate].
  destruct (natAt a (i + 1)) as [cnt|] eqn:Count; [|discriminate].
  rewrite (natAt_ext _ _ _ _ Ext Off), (natAt_ext _ _ _ _ Ext Count).
  apply hslice_ext. exact Ext.
Qed.

Theorem decCV_ext a b q x : ArrExt a b -> decCV a q = Some x -> decCV b q = Some x.
Proof.
  intro Ext. unfold decCV.
  destruct (handleAt NameKind a q) as [name|] eqn:Name; [|discriminate].
  destruct (hlist NameKind a (q + 1)) as [levels|] eqn:Levels; [|discriminate].
  destruct (handleAt ExprKind a (q + 3)) as [ty|] eqn:Ty; [|discriminate].
  rewrite (handleAt_ext _ _ _ _ _ Ext Name), (hlist_ext _ _ _ _ _ Ext Levels),
          (handleAt_ext _ _ _ _ _ Ext Ty). trivial.
Qed.

Theorem decVG_ext a b q x : ArrExt a b -> decVG a q = Some x -> decVG b q = Some x.
Proof.
  intro Ext. unfold decVG.
  destruct (natAt a q) as [code|] eqn:Code; [|discriminate].
  rewrite (natAt_ext _ _ _ _ Ext Code).
  destruct (decVK code) as [vk|]; [|discriminate].
  destruct (decCV a (q + 1)) as [header|] eqn:Header; [|discriminate].
  destruct (handleAt ExprKind a (q + 5)) as [val|] eqn:Val; [|discriminate].
  rewrite (decCV_ext _ _ _ _ Ext Header), (handleAt_ext _ _ _ _ _ Ext Val). trivial.
Qed.

End AguaLEnvRec.
Print Assumptions AguaLEnvRec.handleAt_spec.
Print Assumptions AguaLEnvRec.decVG_ext.
