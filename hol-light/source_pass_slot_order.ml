(* Accepted class reading fixes the ordering used by the actual generator. *)
open Con_leche;;
open Source_slot_motive_prior;;
open Source_block_seed_run;;
let SOURCE_CHECKED_CLASSES_SLOTS_ORDERED = prove
 (`!r env p params ctors rd ms. source_checkBlockClasses r env p params ctors=INR(rd,ms) ==>
   source_slotsOrdered 0(source_readSlots rd)`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN MESON_TAC[SOURCE_CLASS_READ_ORDERED]);;
let SOURCE_BLOCK_PASS_SLOTS_ORDERED = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   source_slotsOrdered 0(source_readSlots(source_passReading q))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> ACCEPT_TAC(MATCH_MP SOURCE_CHECKED_CLASSES_SLOTS_ORDERED th)));;
let SOURCE_PASS_GENERATOR_SLOTS_ORDERED = prove
 (`!r fe p isRec q g. source_checkBlockPass r fe p isRec=INR q /\
   source_genSlots g=source_readSlots(source_passReading q) ==> source_slotsOrdered 0(source_genSlots g)`,
  MESON_TAC[SOURCE_BLOCK_PASS_SLOTS_ORDERED]);;
let SOURCE_PASS_GENERATED_MINOR_MOTIVE_RANGE = prove
 (`!r fe p isRec q g s c ctor ihs. source_checkBlockPass r fe p isRec=INR q /\
   source_genSlots g=source_readSlots(source_passReading q) /\
   source_nthOption(source_genSlots g)s=SOME(SourceMinor c ctor ihs) ==>
   source_fvarRange(source_motVar g c)<=source_genNumParams g+s`,
  MESON_TAC[SOURCE_PASS_GENERATOR_SLOTS_ORDERED;SOURCE_ORDERED_MINOR_MOTVAR_RANGE]);;
let source_pass_slot_order_theorems=[
 "SOURCE_CHECKED_CLASSES_SLOTS_ORDERED",SOURCE_CHECKED_CLASSES_SLOTS_ORDERED;
 "SOURCE_BLOCK_PASS_SLOTS_ORDERED",SOURCE_BLOCK_PASS_SLOTS_ORDERED;
 "SOURCE_PASS_GENERATOR_SLOTS_ORDERED",SOURCE_PASS_GENERATOR_SLOTS_ORDERED;
 "SOURCE_PASS_GENERATED_MINOR_MOTIVE_RANGE",SOURCE_PASS_GENERATED_MINOR_MOTIVE_RANGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PASS SLOT ORDER VERIFIED] %s\n%!" name)source_pass_slot_order_theorems;;
