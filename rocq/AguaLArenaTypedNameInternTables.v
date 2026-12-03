(** Concrete NTables.push from pinned ConRon/Arena/Store.lean:421-444.
    All three columns are updated by the actual generic table push. The
    source's temporary detachment of a table has the same value semantics
    as replacing that field with the result of pushing the old table.

    The raw operation is deliberately unguarded. Its handle arithmetic is
    modular UInt32 addition, including outside capacity. Field and lookup
    correctness below require precisely the narrow index/tier bounds.
    Nat payloads and offsets are not restricted to machine words. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleFields
 AguaLArenaHandleEta AguaLArenaTable AguaLArenaColumns AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameProjection AguaLArenaTypedNameOperations.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleEta
 AguaLArenaTable AguaLArenaColumns AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameProjection AguaLArenaTypedNameOperations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedNameInternTables.

Definition nViewTag (v:NNodeView) : Z := match v with
 | NAnonymous=>0 | NString _ _=>1 | NNumber _ _=>2 end.
Definition nViewEq (v w:NNodeView) : bool := match v,w with
 | NAnonymous,NAnonymous=>true
 | NString p s,NString q t=>nStringKeyEq(p,s)(q,t)
 | NNumber p n,NNumber q m=>nNumberKeyEq(p,n)(q,m)
 | _,_=>false end.

Lemma n_unit_eq_law : EqbLaw(fun _ _ : unit=>true).
Proof. intros [] [];split;intros _;reflexivity. Qed.
Lemma n_view_eq_law : EqbLaw nViewEq.
Proof.
 intros v w;destruct v as[|p s|p n];destruct w as[|q t|q m];
 cbn[nViewEq];try(split;intro Bad;discriminate).
 - split;intros _;reflexivity.
 - rewrite(n_string_key_eq_law(p,s)(q,t));split;intro Same;inversion Same;reflexivity.
 - rewrite(n_number_key_eq_law(p,n)(q,m));split;intro Same;inversion Same;reflexivity.
Qed.
Lemma n_view_eq_refl v : nViewEq v v=true.
Proof. apply n_view_eq_law;reflexivity. Qed.

Definition nFreshHandle (tb:NTables) (v:NNodeView) (tr:bits 32) : handle NameKind :=
 @narrow NameKind(nViewTag v)(HU tr)(Z.of_nat(nTableSizeOf tb v)).

Definition nTablePush (tb:NTables) (v:NNodeView) (d:word) (h:handle NameKind) : NTables :=
 match v with
 | NAnonymous=>MakeNTables(push(fun _ _ : unit=>true)(nAnons tb)tt d h)(nStrs tb)(nNums tb)
 | NString p s=>MakeNTables(nAnons tb)(push nStringKeyEq(nStrs tb)(p,s)d h)(nNums tb)
 | NNumber p n=>MakeNTables(nAnons tb)(nStrs tb)(push nNumberKeyEq(nNums tb)(p,n)d h)
 end.
Definition nTablesPush (tb:NTables) (v:NNodeView) (d:word) (tr:bits 32) : NTables*handle NameKind :=
 let h:=nFreshHandle tb v tr in(nTablePush tb v d h,h).

(** UInt32.ofNat on the index in upstream is absorbed by the final mod.
    This equation is unconditional, not a no-overflow theorem. *)
Theorem n_fresh_value tb v tr : value(nFreshHandle tb v tr)=
 (HU tr*2147483648+nViewTag v*67108864+Z.of_nat(nTableSizeOf tb v)) mod hmodulus.
Proof. unfold nFreshHandle,narrow;apply value_H. Qed.
Theorem n_fresh_value_uint32_index tb v tr : value(nFreshHandle tb v tr)=
 (HU tr*2147483648+nViewTag v*67108864+HU(HW(Z.of_nat(nTableSizeOf tb v)))) mod hmodulus.
Proof.
 rewrite n_fresh_value,HU_HW.
 rewrite (Z.add_mod (HU tr*2147483648+nViewTag v*67108864)
   (Z.of_nat(nTableSizeOf tb v)) hmodulus) by (unfold hmodulus;lia).
 rewrite (Z.add_mod (HU tr*2147483648+nViewTag v*67108864)
   (Z.of_nat(nTableSizeOf tb v) mod hmodulus) hmodulus) by (unfold hmodulus;lia).
 rewrite Z.mod_mod by (unfold hmodulus;lia);reflexivity.
Qed.
Theorem n_fresh_fields tb v tr : 0<=HU tr<2 ->
 Z.of_nat(nTableSizeOf tb v)<nameIndexCap ->
 isWide(nFreshHandle tb v tr)=false /\ tag(nFreshHandle tb v tr)=nViewTag v /\
 tier(nFreshHandle tb v tr)=HU tr /\
 index(nFreshHandle tb v tr)=Z.of_nat(nTableSizeOf tb v).
Proof.
 intros Tier Cap;apply narrow_fields;[destruct v;cbn[nViewTag];lia|exact Tier|].
 unfold nameIndexCap in Cap;split;[apply Nat2Z.is_nonneg|exact Cap].
Qed.

Lemma n_nth_error_append_one A (xs:list A) a i :
 nth_error(xs++[a])i=if Nat.eqb i(List.length xs)then Some a else nth_error xs i.
Proof.
 revert i;induction xs as[|x xs IH].
 - intros[|i];cbn[nth_error List.length Nat.eqb app];rewrite ?nth_error_nil;reflexivity.
 - intros[|i];cbn[nth_error List.length Nat.eqb app];[reflexivity|apply IH].
Qed.
Lemma n_nth_error_end A (xs:list A) : nth_error xs(List.length xs)=None.
Proof. induction xs as[|x xs IH];cbn[nth_error List.length];[reflexivity|exact IH]. Qed.
Lemma n_nth_append_before A (xs:list A) a i fallback :
 (i<List.length xs)%nat -> nth i(xs++[a])fallback=nth i xs fallback.
Proof.
 revert i;induction xs as[|x xs IH];intros[|i] Less;cbn[List.length]in Less;
 cbn[nth app];try lia;try reflexivity;apply IH;lia.
Qed.
Lemma n_nth_append_last A (xs:list A) a fallback :
 nth(List.length xs)(xs++[a])fallback=a.
Proof. induction xs as[|x xs IH];cbn[List.length nth app];[reflexivity|exact IH]. Qed.
Lemma n_map_nth_bound A B (f:A->B) xs i v :
 option_map f(nth_error xs i)=Some v -> (i<List.length xs)%nat.
Proof.
 destruct(nth_error xs i)eqn:At;cbn[option_map];[|discriminate].
 intros _;apply nth_error_Some;rewrite At;discriminate.
Qed.

Definition nAtNew (tb:NTables) (v:NNodeView) (h:handle NameKind) : bool :=
 (tag h=?nViewTag v) && Nat.eqb(Z.to_nat(index h))(nTableSizeOf tb v).

Theorem n_table_get_push tb w d fresh h :
 nTableGet(nTablePush tb w d fresh)h=
 if nAtNew tb w h then Some w else nTableGet tb h.
Proof.
 destruct w as[|p s|p n];unfold nTableGet,nTablePush,nAtNew,nViewTag,nTableSizeOf;
 cbn[nAnons nStrs nNums push nodes].
 - destruct(tag h=?0);cbn[andb];[|reflexivity].
   rewrite n_nth_error_append_one;destruct(Nat.eqb(Z.to_nat(index h))(List.length(nodes(nAnons tb))));reflexivity.
 - destruct(tag h=?0)eqn:T0.
   + assert(T1:(tag h=?1)=false)by(apply Z.eqb_neq;apply Z.eqb_eq in T0;lia).
     rewrite T1;reflexivity.
   + destruct(tag h=?1);cbn[andb];[|reflexivity].
     rewrite n_nth_error_append_one;destruct(Nat.eqb(Z.to_nat(index h))(List.length(nodes(nStrs tb))));reflexivity.
 - destruct(tag h=?0)eqn:T0.
   + assert(T2:(tag h=?2)=false)by(apply Z.eqb_neq;apply Z.eqb_eq in T0;lia).
     rewrite T2;reflexivity.
   + destruct(tag h=?1)eqn:T1.
     * assert(T2:(tag h=?2)=false)by(apply Z.eqb_neq;apply Z.eqb_eq in T1;lia).
       rewrite T2;reflexivity.
     * destruct(tag h=?2);cbn[andb];[|reflexivity].
       rewrite n_nth_error_append_one;destruct(Nat.eqb(Z.to_nat(index h))(List.length(nodes(nNums tb))));reflexivity.
Qed.

Theorem n_at_new_absent tb w h : nAtNew tb w h=true -> nTableGet tb h=None.
Proof.
 unfold nAtNew;rewrite Bool.andb_true_iff,Z.eqb_eq,Nat.eqb_eq.
 intros[Tag Index];destruct w;cbn[nViewTag nTableSizeOf]in Tag,Index;
 unfold nTableGet;rewrite Tag,Index;cbn;rewrite n_nth_error_end;reflexivity.
Qed.

Theorem n_table_push_mono tb w d fresh h v : nTableGet tb h=Some v ->
 nTableGet(nTablePush tb w d fresh)h=Some v.
Proof.
 intro View;rewrite n_table_get_push;destruct(nAtNew tb w h)eqn:At;[|exact View].
 rewrite(n_at_new_absent tb w h At)in View;discriminate.
Qed.
Theorem n_table_push_inv tb w d fresh h v :
 nTableGet(nTablePush tb w d fresh)h=Some v ->
 nTableGet tb h=Some v \/ (nAtNew tb w h=true /\ v=w).
Proof.
 rewrite n_table_get_push;destruct(nAtNew tb w h)eqn:At;intro View.
 - right;split;[reflexivity|injection View as Same;symmetry;exact Same].
 - left;exact View.
Qed.
Theorem n_table_get_narrow tb h v : nTableGet tb h=Some v -> isWide h=false.
Proof.
 intro View;unfold nTableGet in View;destruct(isWide h)eqn:Wide;[|reflexivity].
 assert(Tag:tag h=4)by(unfold tag;rewrite Wide;reflexivity).
 rewrite Tag in View;discriminate.
Qed.
Theorem n_fresh_at_new tb w tr : 0<=HU tr<2 ->
 Z.of_nat(nTableSizeOf tb w)<nameIndexCap -> nAtNew tb w(nFreshHandle tb w tr)=true.
Proof.
 intros Tier Cap;destruct(n_fresh_fields tb w tr Tier Cap)as[Wide[Tag[T Index]]].
 unfold nAtNew;rewrite Tag,Index,Nat2Z.id,Z.eqb_refl,Nat.eqb_refl;reflexivity.
Qed.
Lemma n_tier_by_persistence (h:handle NameKind) : tier h=if persistent h then 0 else 1.
Proof.
 pose proof(handle_tier_bound NameKind h)as Bound.
 unfold persistent;destruct(tier h=?0)eqn:Tier;
 [apply Z.eqb_eq in Tier;exact Tier|apply Z.eqb_neq in Tier;lia].
Qed.
Theorem n_at_new_handle tb w tr h : 0<=HU tr<2 ->
 Z.of_nat(nTableSizeOf tb w)<nameIndexCap -> isWide h=false ->
 nAtNew tb w h=true -> persistent h=persistent(nFreshHandle tb w tr) ->
 h=nFreshHandle tb w tr.
Proof.
 intros Tier Cap Wide At Pers.
 destruct(n_fresh_fields tb w tr Tier Cap)as[NewWide[NewTag[NewTier NewIndex]]].
 unfold nAtNew in At;apply Bool.andb_true_iff in At;destruct At as[Tag Index].
 apply Z.eqb_eq in Tag;apply Nat.eqb_eq in Index.
 assert(Nonnegative:0<=index h)by(exact(proj1(handle_index_bound NameKind h))).
 apply(f_equal Z.of_nat)in Index;rewrite Z2Nat.id in Index by exact Nonnegative.
 apply handle_fields_ext.
 - rewrite Wide,NewWide;reflexivity.
 - rewrite NewTag;exact Tag.
 - rewrite(n_tier_by_persistence h),(n_tier_by_persistence(nFreshHandle tb w tr)),Pers;reflexivity.
 - rewrite NewIndex;exact Index.
Qed.
Theorem n_table_push_new tb w d tr : 0<=HU tr<2 ->
 Z.of_nat(nTableSizeOf tb w)<nameIndexCap ->
 nTableGet(fst(nTablesPush tb w d tr))(snd(nTablesPush tb w d tr))=Some w.
Proof.
 intros Tier Cap;cbn[nTablesPush fst snd];rewrite n_table_get_push,
 (n_fresh_at_new tb w tr Tier Cap);reflexivity.
Qed.

Theorem n_table_find_push tb w d fresh v :
 nTableFind(nTablePush tb w d fresh)v=
 if nViewEq v w then Some fresh else nTableFind tb v.
Proof.
 destruct w,v;cbn[nTablePush nTableFind nViewEq nAnons nStrs nNums];try reflexivity;
 rewrite find_push by first[exact n_unit_eq_law|exact n_string_key_eq_law|exact n_number_key_eq_law];
 reflexivity.
Qed.
Theorem n_table_push_sized tb w d fresh : NTablesSized tb -> NTablesSized(nTablePush tb w d fresh).
Proof.
 intros[A[S N]];destruct w;unfold NTablesSized;cbn[nTablePush nAnons nStrs nNums push nodes derived];
 repeat rewrite app_length;cbn[List.length];repeat split;lia.
Qed.
Theorem n_table_push_count tb w d fresh :
 nTableCount(nTablePush tb w d fresh)=Datatypes.S(nTableCount tb).
Proof.
 destruct w;unfold nTableCount;cbn[nTablePush nAnons nStrs nNums push nodes];
 rewrite app_length;cbn[List.length];lia.
Qed.
Theorem n_table_push_size_cases tb w d fresh v :
 nTableSizeOf(nTablePush tb w d fresh)v=nTableSizeOf tb v \/
 (nTableSizeOf(nTablePush tb w d fresh)v=Datatypes.S(nTableSizeOf tb w) /\
  nTableSizeOf tb v=nTableSizeOf tb w).
Proof.
 destruct w,v;cbn[nTablePush nTableSizeOf nAnons nStrs nNums push nodes];
 try(left;reflexivity);right;rewrite app_length;cbn[List.length];(split;[lia|reflexivity]).
Qed.
Theorem n_table_push_cap tb w d fresh :
 (forall v,Z.of_nat(nTableSizeOf tb v)<=nameIndexCap) ->
 Z.of_nat(nTableSizeOf tb w)<nameIndexCap ->
 forall v,Z.of_nat(nTableSizeOf(nTablePush tb w d fresh)v)<=nameIndexCap.
Proof.
 intros Cap Room v;destruct(n_table_push_size_cases tb w d fresh v)as[Same|[New _]].
 - rewrite Same;apply Cap.
 - rewrite New,Nat2Z.inj_succ;lia.
Qed.

Theorem n_table_push_derived_old tb w d fresh h v : NTablesSized tb ->
 nTableGet tb h=Some v -> nTableDerAt(nTablePush tb w d fresh)h=nTableDerAt tb h.
Proof.
 intros[A[S N]];unfold nTableGet,nTableDerAt;intro View.
 destruct(tag h=?0)eqn:T0;[|destruct(tag h=?1)eqn:T1;[|destruct(tag h=?2)eqn:T2;[|discriminate]]];
 destruct w;cbn[nTablePush nAnons nStrs nNums derivedAt push derived];try reflexivity;
 apply n_nth_append_before;
 first[rewrite A|rewrite S|rewrite N];eapply n_map_nth_bound;exact View.
Qed.
Theorem n_table_push_derived_new tb w d tr : NTablesSized tb -> 0<=HU tr<2 ->
 Z.of_nat(nTableSizeOf tb w)<nameIndexCap ->
 nTableDerAt(fst(nTablesPush tb w d tr))(snd(nTablesPush tb w d tr))=d.
Proof.
 intros[A[S N]]Tier Cap;cbn[nTablesPush fst snd].
 destruct(n_fresh_fields tb w tr Tier Cap)as[Wide[Tag[T Index]]].
 unfold nTableDerAt;rewrite Tag,Index,Nat2Z.id.
 destruct w;cbn[nViewTag nTableSizeOf nTablePush nAnons nStrs nNums derivedAt push derived];
 first[rewrite <- A|rewrite <- S|rewrite <- N];apply n_nth_append_last.
Qed.

End AguaLArenaTypedNameInternTables.
Print Assumptions AguaLArenaTypedNameInternTables.n_fresh_value_uint32_index.
Print Assumptions AguaLArenaTypedNameInternTables.n_table_push_inv.
Print Assumptions AguaLArenaTypedNameInternTables.n_table_find_push.
Print Assumptions AguaLArenaTypedNameInternTables.n_table_push_derived_new.
