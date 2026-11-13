(** The real pool frontier relation from Arena/Pool.lean.  Existing
    string slices are preserved by agreement below the old top; scratch
    mode additionally records the saved persistent frontier. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaNamePoolBytes AguaLArenaHandleBitOps.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaNamePoolBytes AguaLArenaHandleBitOps.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPoolPrefix.
Definition PoolPrefixAgree before after top := forall address,
  U address<U top -> poolRead after address=poolRead before address.
Definition PoolSliceLive m offset length :=
  U offset+U length<=U(poolTop m) /\
  (U(poolTop m)<1099511627776 \/ 1099511627776<=U offset \/ U offset+U length<=U(poolSavedTop m)).
Local Opaque word byte U W add poolRead poolTop poolSavedTop.
Theorem pool_prefix_reflexive m top : PoolPrefixAgree m m top.
Proof. intros a Bound;reflexivity. Qed.
Theorem pool_prefix_transitive m middle final top :
  PoolPrefixAgree m middle top -> PoolPrefixAgree middle final top -> PoolPrefixAgree m final top.
Proof. intros First Second a Bound;rewrite(Second a Bound);apply First;exact Bound. Qed.
Theorem name_pool_bytes_prefix before after top offset length :
  PoolPrefixAgree before after top -> U offset+U length<=U top ->
  namePoolBytes after offset length=namePoolBytes before offset length.
Proof.
  intros Agree Inside;unfold namePoolBytes;apply map_ext_in;intros i Member.
  apply in_seq in Member;destruct Member as [Nonnegative Index].
  assert (I:0<=Z.of_nat i<U length).
  { pose proof(U_range length);lia. }
  assert (Word:U(W(Z.of_nat i))=Z.of_nat i).
  { apply word_constant_value;pose proof(U_range length);lia. }
  assert (Address:U(add offset (W(Z.of_nat i)))=U offset+Z.of_nat i).
  { rewrite add_unsigned,Word;apply Z.mod_small;pose proof(U_range offset);pose proof(U_range top);lia. }
  rewrite(Agree (add offset (W(Z.of_nat i)))) by (rewrite Address;lia);reflexivity.
Qed.
Theorem name_pool_bytes_live before after offset length :
  PoolPrefixAgree before after (poolTop before) -> PoolSliceLive before offset length ->
  namePoolBytes after offset length=namePoolBytes before offset length.
Proof. intros Agree [Inside Saved];apply(name_pool_bytes_prefix before after (poolTop before) offset length Agree Inside). Qed.
Print Assumptions name_pool_bytes_live.
End AguaLArenaPoolPrefix.
