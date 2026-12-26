/* RAM : harnais à 0, code du filtre à 0x2000 (superposé par mkimg.py), variables à 0x3000,
   cas de test à 0x4000 (hors programme), pile en haut des 32 Kio.  Mémoire d'instructions : 16 Kio (IADDR=12). */
ENTRY(_start)
SECTIONS {
  . = 0;
  .text : { *(.text.init) *(.text*) }
  ASSERT(. <= 0x2000, "harnais trop grand")
  . = 0x3000;
  .rodata : { *(.rodata*) }
  .data : { *(.data* .sdata*) }
  .bss : { *(.sbss* .bss*) *(COMMON) }
  ASSERT(. <= 0x4000, "variables trop grandes")
}
