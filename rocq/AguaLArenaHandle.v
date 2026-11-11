(** The con-ron arena's phantom-kind handles are exactly 32 finite bits.
    The low-word bridge is independent of record/table interpretation. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words.
Import X64Words.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaHandle.
Inductive kind := ExprKind | NameKind | LevelKind | LevelsKind.
Record handle (k:kind) := Handle { handleBits : bits 32 }.
Arguments Handle {k} _.
Arguments handleBits {k} _.
Definition hmodulus : Z := 4294967296.
Definition HW z := ofZ 32 z.
Definition HU w := unsigned 32 w.
Definition H {k} z : handle k := Handle (HW z).
Definition value {k} (h:handle k) := HU (handleBits h).
Definition decode {k} (w:word) : handle k := H (U w).
Definition encode {k} (h:handle k) : word := W (value h).
Definition narrow {k} tag tier index : handle k := H (tier*2147483648+tag*67108864+index).
Definition wide {k} tier index : handle k := H (tier*2147483648+1073741824+index).
Definition isWide {k} (h:handle k) := (value h/1073741824 mod 2 =? 1).
Definition tag {k} (h:handle k) := if isWide h then 4 else value h/67108864 mod 16.
Definition tier {k} (h:handle k) := value h/2147483648.
Definition index {k} (h:handle k) := if isWide h then value h mod 1073741824 else value h mod 67108864.
Definition persistent {k} (h:handle k) := (tier h=?0).
Lemma HU_HW z : HU (HW z)=z mod hmodulus.
Proof. apply unsigned_ofZ. Qed.
Lemma HU_range w : 0<=HU w<hmodulus.
Proof. apply unsigned_range. Qed.
Lemma HW_HU w : HW (HU w)=w.
Proof. apply ofZ_unsigned. Qed.
Lemma value_range k (h:handle k) : 0<=value h<hmodulus.
Proof. apply HU_range. Qed.
Lemma value_H k z : value (@H k z)=z mod hmodulus.
Proof. apply HU_HW. Qed.
Lemma value_injective k (h j:handle k) : value h=value j -> h=j.
Proof. destruct h as [h],j as [j]; intro Eq; f_equal; apply unsigned_injective; exact Eq. Qed.
Theorem decode_encode k (h:handle k) : decode (encode h)=h.
Proof.
  apply value_injective; unfold decode,encode; rewrite value_H,U_W.
  rewrite (Z.mod_small (value h) wordModulus) by (pose proof (value_range k h); unfold hmodulus,wordModulus in *; lia).
  apply Z.mod_small,value_range.
Qed.
Theorem encode_decode k w : U w<hmodulus -> @encode k (decode w)=w.
Proof.
  intro Fit; unfold encode,decode; rewrite value_H,Z.mod_small; [apply W_U|pose proof (U_range w); lia].
Qed.
Theorem decode_injective k x y : U x<hmodulus -> U y<hmodulus ->
  @decode k x=decode y -> x=y.
Proof.
  intros X Y Eq; apply (f_equal value) in Eq; unfold decode in Eq; rewrite !value_H in Eq.
  rewrite !Z.mod_small in Eq by (pose proof (U_range x); pose proof (U_range y); lia).
  apply U_injective,Eq.
Qed.
Theorem narrow_value k g t i : 0<=g<16 -> 0<=t<2 -> 0<=i<67108864 ->
  value (@narrow k g t i)=t*2147483648+g*67108864+i.
Proof. intros G T I; unfold narrow; rewrite value_H; apply Z.mod_small; unfold hmodulus; lia. Qed.
Theorem wide_value k t i : 0<=t<2 -> 0<=i<1073741824 ->
  value (@wide k t i)=t*2147483648+1073741824+i.
Proof. intros T I; unfold wide; rewrite value_H; apply Z.mod_small; unfold hmodulus; lia. Qed.
Print Assumptions decode_injective.
End AguaLArenaHandle.
