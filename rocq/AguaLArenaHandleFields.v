(** Both faithful con-ron handle layouts round-trip through shape, tag,
    tier and index; the wide bit is retained to avoid the tag-four collision. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import AguaLArenaHandle.
Import AguaLArenaHandle.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaHandleFields.
Lemma narrow_divisions g t i : 0<=g<16 -> 0<=t<2 -> 0<=i<67108864 ->
  (t*2147483648+g*67108864+i)/1073741824=2*t /\
  (t*2147483648+g*67108864+i)/67108864=32*t+g /\
  (t*2147483648+g*67108864+i)/2147483648=t /\
  (t*2147483648+g*67108864+i) mod 67108864=i.
Proof.
  intros G T I; split.
  - symmetry; apply Z.div_unique with (r:=g*67108864+i); [left; lia|lia].
  - split.
    + symmetry; apply Z.div_unique with (r:=i); [left; lia|lia].
    + split.
      * symmetry; apply Z.div_unique with (r:=g*67108864+i); [left; lia|lia].
      * symmetry; apply Z.mod_unique with (q:=32*t+g); [left; lia|lia].
Qed.
Lemma wide_divisions t i : 0<=t<2 -> 0<=i<1073741824 ->
  (t*2147483648+1073741824+i)/1073741824=2*t+1 /\
  (t*2147483648+1073741824+i)/2147483648=t /\
  (t*2147483648+1073741824+i) mod 1073741824=i.
Proof.
  intros T I; split.
  - symmetry; apply Z.div_unique with (r:=i); [left; lia|lia].
  - split.
    + symmetry; apply Z.div_unique with (r:=1073741824+i); [left; lia|lia].
    + symmetry; apply Z.mod_unique with (q:=2*t+1); [left; lia|lia].
Qed.
Lemma even_mod_two t : (2*t) mod 2=0.
Proof. symmetry; apply Z.mod_unique with (q:=t); [left; lia|lia]. Qed.
Lemma odd_mod_two t : (2*t+1) mod 2=1.
Proof. symmetry; apply Z.mod_unique with (q:=t); [left; lia|lia]. Qed.
Theorem narrow_fields k g t i : 0<=g<16 -> 0<=t<2 -> 0<=i<67108864 ->
  isWide (@narrow k g t i)=false /\ tag (@narrow k g t i)=g /\
  tier (@narrow k g t i)=t /\ index (@narrow k g t i)=i.
Proof.
  intros G T I; destruct (narrow_divisions g t i G T I) as [D30 [D26 [D31 M26]]].
  assert (Shape:isWide (@narrow k g t i)=false).
  { unfold isWide; rewrite narrow_value by assumption; rewrite D30,even_mod_two; reflexivity. }
  split; [exact Shape|split].
  - unfold tag; rewrite Shape,narrow_value by assumption; rewrite D26.
    symmetry; apply Z.mod_unique with (q:=2*t); [left; lia|lia].
  - split; [unfold tier|unfold index; rewrite Shape]; rewrite narrow_value by assumption; assumption.
Qed.
Theorem wide_fields k t i : 0<=t<2 -> 0<=i<1073741824 ->
  isWide (@wide k t i)=true /\ tag (@wide k t i)=4 /\
  tier (@wide k t i)=t /\ index (@wide k t i)=i.
Proof.
  intros T I; destruct (wide_divisions t i T I) as [D30 [D31 M30]].
  assert (Shape:isWide (@wide k t i)=true).
  { unfold isWide; rewrite wide_value by assumption; rewrite D30,odd_mod_two; reflexivity. }
  split; [exact Shape|split; [unfold tag; rewrite Shape; reflexivity|]].
  split; [unfold tier|unfold index; rewrite Shape]; rewrite wide_value by assumption; assumption.
Qed.
Theorem handle_tier_bound k (h:handle k) : 0<=tier h<2.
Proof.
  pose proof (value_range k h) as Range; unfold tier,hmodulus in *.
  split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; lia].
Qed.
Theorem handle_index_bound k (h:handle k) :
  0<=index h<(if isWide h then 1073741824 else 67108864).
Proof. unfold index; destruct (isWide h); apply Z.mod_pos_bound; lia. Qed.
Print Assumptions narrow_fields.
Print Assumptions wide_fields.
End AguaLArenaHandleFields.
