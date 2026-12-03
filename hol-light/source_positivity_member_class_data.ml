(* Different members of the actual mutual group select the same stored
   datum as their owner occurrence, while their member indices stay distinct. *)
open Con_leche;;
open Source_positivity_selected_datum;;
open Source_stored_mutual_choice;;
open Source_generated_stored_maps;;
let SOURCE_POS_NODE_MEMBER_DATUM = prove
 (`!S env cval blocks current rows b D n.
   source_lfpFormerRecords S env cval(APPEND blocks[current]) /\ ~(b=0) /\
   D=source_posDatum blocks current rows b /\ MEM D(APPEND blocks[current]) /\
   MEM(source_keyName(source_posKey(source_posIndexedNode rows b)))(source_lfpNames D) /\
   MEM n(source_lfpNames D) ==>
   source_storedDatum(APPEND blocks[current])n=D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`APPEND(blocks:source_lfp_datum list)[current]`;
   `D:source_lfp_datum`;`n:kname`;`source_keyName(source_posKey(source_posIndexedNode rows b))`]SOURCE_STORED_DATUM_MUTUAL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[GSYM(REWRITE_RULE[SOURCE_POS_DATUM;ASSUME `~(b=0)`]
    (ASSUME `D=source_posDatum blocks current rows b`))]]);;
let SOURCE_POS_NODE_MEMBER_CLASS_DATA = prove
 (`!S env cval blocks current rows b D n g rd c.
   source_lfpFormerRecords S env cval(APPEND blocks[current]) /\ ~(b=0) /\
   D=source_posDatum blocks current rows b /\ MEM D(APPEND blocks[current]) /\
   MEM(source_keyName(source_posKey(source_posIndexedNode rows b)))(source_lfpNames D) /\
   MEM n(source_lfpNames D) /\ source_majorInd(source_storedClassMajor g rd c)=n ==>
   source_storedClassData(APPEND blocks[current])g rd c=D /\
   source_storedClassMember(APPEND blocks[current])g rd c=source_lfpMember D n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
   `current:source_lfp_datum`;`rows:(source_pos_tree#num#num)list`;`b:num`;`D:source_lfp_datum`;`n:kname`]
   SOURCE_POS_NODE_MEMBER_DATUM) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_STORED_CLASS_DATA;SOURCE_STORED_CLASS_MEMBER]);;
let source_positivity_member_class_data_theorems=[
 "SOURCE_POS_NODE_MEMBER_DATUM",SOURCE_POS_NODE_MEMBER_DATUM;
 "SOURCE_POS_NODE_MEMBER_CLASS_DATA",SOURCE_POS_NODE_MEMBER_CLASS_DATA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY MEMBER CLASS DATA VERIFIED] %s\n%!" name)source_positivity_member_class_data_theorems;;
