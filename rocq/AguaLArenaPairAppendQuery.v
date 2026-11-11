(** The checked 32-bit pair key makes slot equality exactly record equality. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaStoreProbe AguaLArenaPackKey AguaLArenaPairFind.
Import ListNotations X64Words AguaL AguaLArenaStoreProbe AguaLArenaPackKey AguaLArenaPairFind.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPairAppendQuery.
Definition pairMatch (lo hi:mem->word->word->word) m t a b i := eqb (lo m t i) a && eqb (hi m t i) b.
Theorem pair_record_match lo hi m t a b :
  RecordMatch (word*word) (fun m t i key=>lo m t i=fst key /\ hi m t i=snd key) (pairMatch lo hi m t a b) m t (a,b).
Proof.
  intros i [x y] [Low High]; unfold pairMatch; cbn [fst snd] in Low,High; rewrite Low,High,andb_true_iff,!eqb_spec.
  split; [intros [-> ->]; reflexivity|intro Same; inversion Same; auto].
Qed.
Theorem pair_query_key lo hi m t a b : U a<4294967296 -> U b<4294967296 ->
  QueryKey (fun m t i key=>U (lo m t i)<4294967296 /\ U (hi m t i)<4294967296 /\ key=packKey (lo m t i) (hi m t i))
    (pairMatch lo hi m t a b) m t true (packKey a b).
Proof.
  intros A B i K [Low [High Key]]; unfold pairMatch; rewrite andb_true_iff,!eqb_spec; split.
  - intros [L H]; rewrite L,H in Key; exact Key.
  - intros Exact Same; apply pack_key_injective; try assumption; congruence.
Qed.
Theorem pair_match_hash (lo hi:mem->word->word->word) (hashKey:word->word->word) m t a b i :
  pairMatch lo hi m t a b i=true -> hashKey (lo m t i) (hi m t i)=hashKey a b.
Proof.
  unfold pairMatch; rewrite andb_true_iff,!eqb_spec; intros [Low High]; rewrite Low,High; reflexivity.
Qed.
Print Assumptions pair_query_key.
End AguaLArenaPairAppendQuery.
