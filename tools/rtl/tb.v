// Banc : système complet (system.v + mkTop).  S'arrête quand le programme met done_flag à 1 (ou après +cycles),
// imprime la durée de chaque appel (entre deux écritures de mark) puis les mots [lo, hi) de la RAM.
module tb;
  reg clk = 0;
  always #1 clk = !clk;
  wire spi_mosi, spi_clk, spi_csn, lightbulb;
  wire [7:0] led;
  system dut(.clk(clk), .spi_miso(spi_mosi), .led(led), .spi_clk(spi_clk),
             .spi_mosi(spi_mosi), .spi_csn(spi_csn), .lightbulb(lightbulb));
  integer lo, hi, flag, mark, cycles, n, t0, i;
  reg [31:0] prev, cur;
  initial begin
    if (!$value$plusargs("lo=%d", lo)) lo = 0;
    if (!$value$plusargs("hi=%d", hi)) hi = 0;
    if (!$value$plusargs("flag=%d", flag)) flag = 0;
    if (!$value$plusargs("mark=%d", mark)) mark = 0;
    if (!$value$plusargs("cycles=%d", cycles)) cycles = 200000;
    n = 0; t0 = 0; prev = 0;
    while (n < cycles && dut.ram.byte0[flag] != 8'h01) begin
      @(posedge clk);
      n = n + 1;
      cur = {dut.ram.byte3[mark], dut.ram.byte2[mark], dut.ram.byte1[mark], dut.ram.byte0[mark]};
      if (cur != prev) begin
        if (cur[0]) t0 = n; else $display("C %0d", n - t0);
        prev = cur;
      end
    end
    if (dut.ram.byte0[flag] != 8'h01) $display("TIMEOUT");
    $display("CYCLES %0d", n);
    for (i = lo; i < hi; i = i + 1)
      $display("S %02x%02x%02x%02x", dut.ram.byte3[i], dut.ram.byte2[i], dut.ram.byte1[i], dut.ram.byte0[i]);
    $display("END");
    $finish;
  end
endmodule
