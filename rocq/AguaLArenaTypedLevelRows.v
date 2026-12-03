(** Occupied typed level rows have their actual bounded canonical handles.
    The strict row index bound follows from source capP/capS (array length
    <= 2^26) and nth_error success, not from a new handle-fitting premise.
    A scratch row forces scratchOn through the real scrOff clause. The
    parameter handle is explicitly narrow, preserving the source's rejection
    of wide words whose apparent tag is param. Full LDer row data is read
    unchanged. No cons-map or denotation assumption is used. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleFields
 AguaLArenaTable AguaLArenaColumns AguaLArenaUniverseListTables
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedLevelOperations AguaLArenaTypedLevelWF.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaHandleFields
 AguaLArenaTable AguaLArenaColumns AguaLArenaUniverseListTables
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedLevelOperations AguaLArenaTypedLevelWF.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedLevelRows.

Definition lNodeTag (v:LNodeView) : Z := match v with
 |LZeroView=>0|LSuccView _=>1|LMaxView _ _=>2|LIMaxView _ _=>3|LParamView _=>4 end.
Definition LTableRow (tb:LTables) (i:nat) (v:LNodeView) : Prop := match v with
 |LZeroView=>nth_error(nodes(lZeros tb))i=Some tt
 |LSuccView u=>nth_error(nodes(lSuccs tb))i=Some u
 |LMaxView u v=>nth_error(nodes(lMaxs tb))i=Some(u,v)
 |LIMaxView u v=>nth_error(nodes(lIMaxs tb))i=Some(u,v)
 |LParamView n=>nth_error(nodes(lParams tb))i=Some n end.
Definition lRowDerived (tb:LTables) (i:nat) (v:LNodeView) : LDer := match v with
 |LZeroView=>derivedAt unit(handle LevelKind)LDer defaultLDer(lZeros tb)i
 |LSuccView _=>derivedAt (handle LevelKind)(handle LevelKind)LDer defaultLDer(lSuccs tb)i
 |LMaxView _ _=>derivedAt (handle LevelKind*handle LevelKind)(handle LevelKind)LDer defaultLDer(lMaxs tb)i
 |LIMaxView _ _=>derivedAt (handle LevelKind*handle LevelKind)(handle LevelKind)LDer defaultLDer(lIMaxs tb)i
 |LParamView _=>derivedAt (handle NameKind)(handle LevelKind)LDer defaultLDer(lParams tb)i end.
Definition lRowHandle (t:Z) (i:nat) (v:LNodeView) : handle LevelKind :=
 narrow(lNodeTag v)t(Z.of_nat i).
Definition lTierTables (st:LStore) (scratch:bool) : LTables := if scratch then lScr st else lPers st.
Definition lTierTag (scratch:bool) : Z := if scratch then 1 else 0.

Theorem l_node_tag_bound v : 0<=lNodeTag v<16.
Proof. destruct v;cbn[lNodeTag];lia. Qed.

Theorem l_table_row_inside tb i v : LTableRow tb i v -> (i<lTableSizeOf tb v)%nat.
Proof.
 destruct v;cbn[LTableRow lTableSizeOf];intro Row;
 apply nth_error_Some;rewrite Row;discriminate.
Qed.

Theorem l_table_row_bound tb i v :
 (forall node,Z.of_nat(lTableSizeOf tb node)<=levelIndexCap) -> LTableRow tb i v ->
 0<=Z.of_nat i<67108864.
Proof.
 intros Cap Row;pose proof(l_table_row_inside tb i v Row)as Inside.
 pose proof(Cap v)as Bound;unfold levelIndexCap in Bound;lia.
Qed.

Theorem l_row_handle_fields tb t i v : 0<=t<2 ->
 (forall node,Z.of_nat(lTableSizeOf tb node)<=levelIndexCap) -> LTableRow tb i v ->
 isWide(lRowHandle t i v)=false /\ tag(lRowHandle t i v)=lNodeTag v /\
 tier(lRowHandle t i v)=t /\ index(lRowHandle t i v)=Z.of_nat i.
Proof.
 intros Tier Cap Row;unfold lRowHandle;apply narrow_fields;
 [apply l_node_tag_bound|exact Tier|exact(l_table_row_bound tb i v Cap Row)].
Qed.

Theorem l_row_handle_table tb t i v : 0<=t<2 ->
 (forall node,Z.of_nat(lTableSizeOf tb node)<=levelIndexCap) -> LTableRow tb i v ->
 lTableGet tb(lRowHandle t i v)=Some v /\ lTableDerAt tb(lRowHandle t i v)=lRowDerived tb i v.
Proof.
 intros Tier Cap Row;destruct(l_row_handle_fields tb t i v Tier Cap Row)as[Shape[Tag[Mode Index]]].
 unfold lTableGet,lTableDerAt;rewrite Tag,Index,Nat2Z.id.
 destruct v as[|u|u v|u v|n];cbn[lNodeTag LTableRow lRowDerived]in Row|-*;
 rewrite ?Shape,Row;split;reflexivity.
Qed.

Theorem l_table_row_empty i v : ~ LTableRow lTablesEmpty i v.
Proof.
 destruct v;cbn[LTableRow lTablesEmpty lZeros lSuccs lMaxs lIMaxs lParams empty nodes];
 rewrite nth_error_nil;discriminate.
Qed.

Theorem l_wf_tier_capacity hashes st rank scratch : LWFAt hashes st rank ->
 forall node,Z.of_nat(lTableSizeOf(lTierTables st scratch)node)<=levelIndexCap.
Proof.
 intro WF;destruct scratch;[exact(l_wf_cap_s hashes st rank WF)|exact(l_wf_cap_p hashes st rank WF)].
Qed.

Theorem l_wf_scratch_row_open hashes st rank i v : LWFAt hashes st rank ->
 LTableRow(lScr st)i v -> lScratchOn st=true.
Proof.
 intros WF Row;destruct(lScratchOn st)eqn:On;[reflexivity|].
 rewrite(l_wf_scratch_off hashes st rank WF On)in Row.
 exfalso;exact(l_table_row_empty i v Row).
Qed.

Theorem l_wf_row_handle hashes st rank scratch i v : LWFAt hashes st rank ->
 LTableRow(lTierTables st scratch)i v ->
 lStoreView st(lRowHandle(lTierTag scratch)i v)=Some v /\
 lStoreDerived st(lRowHandle(lTierTag scratch)i v)=lRowDerived(lTierTables st scratch)i v.
Proof.
 intros WF Row.
 pose proof(l_wf_tier_capacity hashes st rank scratch WF)as Cap.
 assert(Tier:0<=lTierTag scratch<2)by(destruct scratch;cbn[lTierTag];lia).
 pose proof(l_row_handle_table(lTierTables st scratch)(lTierTag scratch)i v Tier Cap Row)as Table.
 destruct(l_row_handle_fields(lTierTables st scratch)(lTierTag scratch)i v Tier Cap Row)
  as[Shape[Tag[Mode Index]]].
 unfold lStoreView,lStoreDerived,persistent;rewrite Mode.
 destruct scratch;cbn[lTierTag lTierTables]in Row,Table|-*.
 - rewrite(l_wf_scratch_row_open hashes st rank i v WF Row);exact Table.
 - exact Table.
Qed.

Theorem l_wf_row_derived hashes st rank scratch i v : LWFAt hashes st rank ->
 LTableRow(lTierTables st scratch)i v ->
 lRowDerived(lTierTables st scratch)i v=lStoreDerOfView hashes st v.
Proof.
 intros WF Row;destruct(l_wf_row_handle hashes st rank scratch i v WF Row)as[View Derived].
 rewrite <-Derived;exact(l_wf_der_exact hashes st rank WF _ _ View).
Qed.

End AguaLArenaTypedLevelRows.
Print Assumptions AguaLArenaTypedLevelRows.l_row_handle_fields.
Print Assumptions AguaLArenaTypedLevelRows.l_row_handle_table.
Print Assumptions AguaLArenaTypedLevelRows.l_wf_scratch_row_open.
Print Assumptions AguaLArenaTypedLevelRows.l_wf_row_handle.
Print Assumptions AguaLArenaTypedLevelRows.l_wf_row_derived.
